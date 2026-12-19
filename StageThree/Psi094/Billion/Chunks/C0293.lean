import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0293

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (715128832, 717225984]. -/
theorem ok :
    checkFast (trim 717225984 ps) 2728 8
      786294772714849031609 786295484637318383946 22416812756877 22416817433311 p0293
      788599095096835324101 788599807912071759901 22420032410575 22420037091105 = true := by decide +kernel

end Psi094.Billion.Chunks.C0293
