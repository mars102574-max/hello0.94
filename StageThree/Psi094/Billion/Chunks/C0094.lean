import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0094

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (297795584, 299892736]. -/
theorem ok :
    checkFast (trim 299892736 ps) 1136 8
      327429096880633802051 327429610546980538084 21453580041883 21453583903213 p0094
      329734988539672126508 329735503430918349411 21461295942900 21461299808326 = true := by decide +kernel

end Psi094.Billion.Chunks.C0094
