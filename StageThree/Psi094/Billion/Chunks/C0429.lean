import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0429

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1000341504, 1002438656]. -/
theorem ok :
    checkFast (trim 1002438656 ps) 3816 8
      1099887252611821724629 1099888123867035749595 22785845979314 22785851212804 p0429
      1102189752931470770359 1102190625564417362715 22788148620051 22788153857637 = true := by decide +kernel

end Psi094.Billion.Chunks.C0429
