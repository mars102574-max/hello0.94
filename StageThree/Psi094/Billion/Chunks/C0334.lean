import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0334

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (801112064, 803209216]. -/
theorem ok :
    checkFast (trim 803209216 ps) 3056 8
      880830372857462341687 880831126292690996319 22541649169037 22541654013407 p0334
      883134880609245894690 883135635179447332605 22544523708918 22544528557384 = true := by decide +kernel

end Psi094.Billion.Chunks.C0334
