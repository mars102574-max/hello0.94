import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0294

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (717225984, 719323136]. -/
theorem ok :
    checkFast (trim 719323136 ps) 2736 8
      788599095096835324101 788599807912071759901 22420032410575 22420037091105 p0294
      790906404834608841150 790907118588961657462 22423242663707 22423247348333 = true := by decide +kernel

end Psi094.Billion.Chunks.C0294
