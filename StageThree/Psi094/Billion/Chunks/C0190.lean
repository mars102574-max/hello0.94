import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0190

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (499122176, 501219328]. -/
theorem ok :
    checkFast (trim 501219328 ps) 1904 8
      548798280229955539335 548798894819313139359 22021415606679 22021419861225 p0190
      551102434677450089509 551103050207486953331 22026025722736 22026029981378 = true := by decide +kernel

end Psi094.Billion.Chunks.C0190
