import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0144

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (402653184, 404750336]. -/
theorem ok :
    checkFast (trim 404750336 ps) 1536 8
      442721894532515276207 442722463993988399495 21785267759286 21785271825416 p0144
      445028174519353622593 445028745016818999372 21790979518440 21790983588666 = true := by decide +kernel

end Psi094.Billion.Chunks.C0144
