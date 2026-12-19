import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0211

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (543162368, 545259520]. -/
theorem ok :
    checkFast (trim 545259520 ps) 2072 8
      597204976509218808406 597205610749021823776 22114387394823 22114391735385 p0211
      599507515069916918539 599508150236884875788 22118624437338 22118628781996 = true := by decide +kernel

end Psi094.Billion.Chunks.C0211
