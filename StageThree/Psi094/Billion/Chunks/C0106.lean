import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0106

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (322961408, 325058560]. -/
theorem ok :
    checkFast (trim 325058560 ps) 1232 8
      355097230861687892111 355097758880855427065 21542778497287 21542782407769 p0106
      357403841722522169589 357404370904640429113 21549895100280 21549899014858 = true := by decide +kernel

end Psi094.Billion.Chunks.C0106
