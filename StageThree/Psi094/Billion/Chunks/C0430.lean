import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0430

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1002438656, 1004535808]. -/
theorem ok :
    checkFast (trim 1004535808 ps) 3824 8
      1102189752931470770359 1102190625564417362715 22788148620051 22788153857637 p0430
      1104497431040114086919 1104498305056056940931 22790446448573 22790451690255 = true := by decide +kernel

end Psi094.Billion.Chunks.C0430
