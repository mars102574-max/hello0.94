import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0095

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (299892736, 301989888]. -/
theorem ok :
    checkFast (trim 301989888 ps) 1144 8
      329734988539672126508 329735503430918349411 21461295942900 21461299808326 p0095
      332043187440011364012 332043703551736890197 21468958073760 21468961943282 = true := by decide +kernel

end Psi094.Billion.Chunks.C0095
