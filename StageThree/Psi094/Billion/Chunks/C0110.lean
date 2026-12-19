import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0110

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (331350016, 333447168]. -/
theorem ok :
    checkFast (trim 333447168 ps) 1264 8
      364319775793921759160 364320308439230476127 21570972639508 21570976566374 p0110
      366624853812071563597 366625387601271665423 21577909642720 21577913573682 = true := by decide +kernel

end Psi094.Billion.Chunks.C0110
