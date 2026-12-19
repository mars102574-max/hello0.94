import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0143

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (400556032, 402653184]. -/
theorem ok :
    checkFast (trim 402653184 ps) 1528 8
      440416685220124421582 440417253654058656781 21779526173399 21779530235433 p0143
      442721894532515276207 442722463993988399495 21785267759286 21785271825416 = true := by decide +kernel

end Psi094.Billion.Chunks.C0143
