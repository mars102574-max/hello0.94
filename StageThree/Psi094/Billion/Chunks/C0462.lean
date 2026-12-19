import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0462

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1069547520, 1071644672]. -/
theorem ok :
    checkFast (trim 1071644672 ps) 4080 8
      1175987286054269976379 1175988208308360382052 22859396889083 22859402257741 p0462
      1178296284865010754669 1178297208959080284010 22861550680818 22861556053572 = true := by decide +kernel

end Psi094.Billion.Chunks.C0462
