import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0453

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1050673152, 1052770304]. -/
theorem ok :
    checkFast (trim 1052770304 ps) 4008 8
      1155228857032132942639 1155229764662671235780 22839820519848 22839825851642 p0453
      1157538164636517058645 1157539074035343308344 22842012964016 22842018299906 = true := by decide +kernel

end Psi094.Billion.Chunks.C0453
