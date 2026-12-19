import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0431

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1004535808, 1006632960]. -/
theorem ok :
    checkFast (trim 1006632960 ps) 3832 8
      1104497431040114086919 1104498305056056940931 22790446448573 22790451690255 p0431
      1106803210227180941326 1106804085843654490334 22792739484934 22792744730712 = true := by decide +kernel

end Psi094.Billion.Chunks.C0431
