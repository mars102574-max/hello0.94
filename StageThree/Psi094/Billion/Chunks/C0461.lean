import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0461

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1067450368, 1069547520]. -/
theorem ok :
    checkFast (trim 1069547520 ps) 4072 8
      1173679990641052782311 1173680911601365818265 22857238870070 22857244234632 p0461
      1175987286054269976379 1175988208308360382052 22859396889083 22859402257741 = true := by decide +kernel

end Psi094.Billion.Chunks.C0461
