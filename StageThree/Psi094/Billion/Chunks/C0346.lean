import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0346

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (826277888, 828375040]. -/
theorem ok :
    checkFast (trim 828375040 ps) 3152 8
      908504199186127282789 908504966282408790746 22575657369488 22575662263010 p0346
      910810060860724352976 910810829092766444525 22578444470513 22578449368131 = true := by decide +kernel

end Psi094.Billion.Chunks.C0346
