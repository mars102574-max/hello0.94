import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0432

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1006632960, 1008730112]. -/
theorem ok :
    checkFast (trim 1008730112 ps) 3840 8
      1106803210227180941326 1106804085843654490334 22792739484934 22792744730712 p0432
      1109111329701553755246 1109112206712097067830 22795027749094 22795032998968 = true := by decide +kernel

end Psi094.Billion.Chunks.C0432
