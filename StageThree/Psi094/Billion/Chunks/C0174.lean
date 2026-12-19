import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0174

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (465567744, 467664896]. -/
theorem ok :
    checkFast (trim 467664896 ps) 1776 8
      511899915020390592450 511900514373446552237 21944897006145 21944901195155 p0174
      514209776636293549659 514210376958106130156 21949838637798 21949842830904 = true := by decide +kernel

end Psi094.Billion.Chunks.C0174
