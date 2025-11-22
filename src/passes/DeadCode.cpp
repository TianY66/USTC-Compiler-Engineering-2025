#include "DeadCode.hpp"
#include "BasicBlock.hpp"
#include "Instruction.hpp"
#include "logging.hpp"
#include <memory>
#include <vector>
#include <unordered_set>
#include <stdexcept>

// 处理流程：两趟处理，mark 标记有用变量，sweep 删除无用指令
void DeadCode::run() {
    bool changed = false;
    func_info->run();
    do {
        changed = false;
        for (auto &F : m_->get_functions()) {
            auto func = &F;
            // 先删除不可达基本块
            changed |= clear_basic_blocks(func);

            // 每轮重新标记
            marked.clear();
            work_list.clear();
            mark(func);

            // 删除无用指令
            changed |= sweep(func);
        }

        // 再做一轮全局清理
        sweep_globally();
    } while (changed);

    LOG_INFO << "dead code pass erased " << ins_count << " instructions";
}

bool DeadCode::clear_basic_blocks(Function *func) {
    bool changed = false;
    std::vector<BasicBlock *> to_erase;

    for (auto &bb_ref : func->get_basic_blocks()) {
        auto bb = &bb_ref;
        if (bb != func->get_entry_block() &&
            bb->get_pre_basic_blocks().empty()) {
            to_erase.push_back(bb);
            changed = true;
        }
    }

    for (auto bb : to_erase) {
        // 从后继块的前驱列表中移除当前块
        for (auto succ_bb : bb->get_succ_basic_blocks()) {
            succ_bb->remove_pre_basic_block(bb);
        }
        bb->erase_from_parent();
        delete bb;
    }
    return changed;
}

// 标记阶段：从关键指令出发反向遍历 def-use 图
void DeadCode::mark(Function *func) {
    // 1. 找到所有关键指令作为根
    for (auto &bb : func->get_basic_blocks()) {
        for (auto &inst_ref : bb.get_instructions()) {
            Instruction *ins = &inst_ref;
            if (is_critical(ins)) {
                if (!marked[ins]) {
                    marked[ins] = true;
                    work_list.push_back(ins);
                }
            }
        }
    }

    // 2. work_list BFS 反向标记
    while (!work_list.empty()) {
        Instruction *now = work_list.front();
        work_list.pop_front();
        mark(now);
    }
}

void DeadCode::mark(Instruction *ins) {
    // 将当前指令所依赖的定义指令也标记为“有用”
    for (auto op : ins->get_operands()) {
        if (!op) continue;
        auto def_ins = dynamic_cast<Instruction *>(op);
        if (!def_ins) continue;

        // 只标记同一个函数里的定义，避免跨函数污染
        if (def_ins->get_function() != ins->get_function())
            continue;

        if (!marked[def_ins]) {
            marked[def_ins] = true;
            work_list.push_back(def_ins);
        }
    }
}

bool DeadCode::sweep(Function *func) {
    bool changed = false;

    for (auto &bb : func->get_basic_blocks()) {
        std::vector<Instruction *> wait_del;

        // 1. 收集所有“未被标记”的指令
        for (auto &inst_ref : bb.get_instructions()) {
            Instruction *ins = &inst_ref;
            if (!marked[ins]) {
                wait_del.push_back(ins);
            }
        }

        // 2. 统一删除这些指令
        for (auto ins : wait_del) {
            changed = true;

            // 删除前先清理 use_list：把所有使用它的地方的操作数移除
            auto users = ins->get_use_list();
            for (auto &use : users) {
                User *user = use.val_;
                if (auto user_ins = dynamic_cast<Instruction *>(user)) {
                    user_ins->remove_operand(use.arg_no_);
                }
            }

            // 清空操作数
            ins->remove_all_operands();

            // 从基本块中移除并释放
            auto parent_bb = ins->get_parent();
            parent_bb->remove_instr(ins);
            delete ins;
            ++ins_count;
        }
    }

    return changed;
}

bool DeadCode::is_critical(Instruction *ins) {
    // 有副作用的指令一律视为关键指令

    // 1. 调用指令
    if (ins->is_call()) {
        auto call_inst = static_cast<CallInst *>(ins);
        auto callee = call_inst->func_;
        bool is_pure = false;
        try {
            is_pure = func_info->is_pure_function(callee);
        } catch (const std::out_of_range &) {
            is_pure = false;
        }
        return !is_pure;
    }

    // 2. 控制流终结指令
    if (ins->is_br() || ins->is_ret()) {
        return true;
    }

    // 3. 写内存
    if (ins->is_store()) {
        return true;
    }

    
    return false;
}

void DeadCode::sweep_globally() {
    std::vector<Function *> unused_funcs;
    std::vector<GlobalVariable *> unused_globals;

    for (auto &f_r : m_->get_functions()) {
        if (f_r.get_use_list().size() == 0 && f_r.get_name() != "main")
            unused_funcs.push_back(&f_r);
    }
    for (auto &glob_var_r : m_->get_global_variable()) {
        if (glob_var_r.get_use_list().size() == 0)
            unused_globals.push_back(&glob_var_r);
    }

    for (auto func : unused_funcs)
        m_->get_functions().erase(func);
    for (auto glob : unused_globals)
        m_->get_global_variable().erase(glob);
}
