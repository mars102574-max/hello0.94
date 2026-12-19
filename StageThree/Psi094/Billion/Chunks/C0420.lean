import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0420

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (981467136, 983564288]. -/
theorem ok :
    checkFast (trim 983564288 ps) 3744 8
      1079127297491552247834 1079128156738822757642 22764902287276 22764907483902 p0420
      1081434354453569655601 1081435215032850453030 22767249162481 22767254363203 = true := by decide +kernel

end Psi094.Billion.Chunks.C0420
