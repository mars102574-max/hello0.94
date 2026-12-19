import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0210

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (541065216, 543162368]. -/
theorem ok :
    checkFast (trim 543162368 ps) 2064 8
      594903565608029157429 594904198920712116402 22110133961318 22110138297784 p0210
      597204976509218808406 597205610749021823776 22114387394823 22114391735385 = true := by decide +kernel

end Psi094.Billion.Chunks.C0210
