import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0142

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (398458880, 400556032]. -/
theorem ok :
    checkFast (trim 400556032 ps) 1520 8
      438111747451767616578 438112314854922859455 21773754447648 21773758505586 p0142
      440416685220124421582 440417253654058656781 21779526173399 21779530235433 = true := by decide +kernel

end Psi094.Billion.Chunks.C0142
