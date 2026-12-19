import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0100

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (310378496, 312475648]. -/
theorem ok :
    checkFast (trim 312475648 ps) 1184 8
      341270812053958459285 341271332995820094458 21499083556113 21499087442019 p0100
      343575448995032497352 343575971128582732390 21506487701031 21506491591033 = true := by decide +kernel

end Psi094.Billion.Chunks.C0100
