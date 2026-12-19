# 0.94

## 中文

阶段一证明实数区间 $11 < x \le 10^7$ 上的 $|\psi(x)-x| \le (47/50)\sqrt{x}$。25 批任务从 [A00001](BatchA00001A01000.lean) 到 [A25000](BatchA24001A25000.lean)，先拼成[整数端点定理](StageOneIntegerRoot.lean)，再推出[实数区间结论](Buthe/StageOne/LowBound.lean)。

全项目统一使用 Lean 4.34.1。在仓库根目录运行 `lake build` 构建阶段一。完整验证见[项目自述](../README.md#中文)。

## English

Stage One targets $|\psi(x)-x| \le (47/50)\sqrt{x}$ for real $11 < x \le 10^7$. The 25 batches from [A00001](BatchA00001A01000.lean) through [A25000](BatchA24001A25000.lean) yield the [integer endpoint theorem](StageOneIntegerRoot.lean) used by the [real-interval argument](Buthe/StageOne/LowBound.lean).

Every stage uses Lean 4.34.1. Run `lake build` at the repository root for Stage One. See the [project README](../README.md#english) for full verification.
