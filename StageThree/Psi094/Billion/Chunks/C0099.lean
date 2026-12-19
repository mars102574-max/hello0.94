import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0099

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (308281344, 310378496]. -/
theorem ok :
    checkFast (trim 310378496 ps) 1176 8
      338963031425841642404 338963551166190620485 21491629213691 21491633095501 p0099
      341270812053958459285 341271332995820094458 21499083556113 21499087442019 = true := by decide +kernel

end Psi094.Billion.Chunks.C0099
