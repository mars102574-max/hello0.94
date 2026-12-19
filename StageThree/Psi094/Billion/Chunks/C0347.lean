import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0347

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (828375040, 830472192]. -/
theorem ok :
    checkFast (trim 830472192 ps) 3160 8
      910810060860724352976 910810829092766444525 22578444470513 22578449368131 p0347
      913116534195083512808 913117303658742566669 22581224524482 22581229426196 = true := by decide +kernel

end Psi094.Billion.Chunks.C0347
