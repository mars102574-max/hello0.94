import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0421

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (983564288, 985661440]. -/
theorem ok :
    checkFast (trim 985661440 ps) 3752 8
      1081434354453569655601 1081435215032850453030 22767249162481 22767254363203 p0421
      1083746373227700890149 1083747235340712502675 22769591038999 22769596243817 = true := by decide +kernel

end Psi094.Billion.Chunks.C0421
