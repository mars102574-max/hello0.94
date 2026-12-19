import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0117

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (346030080, 348127232]. -/
theorem ok :
    checkFast (trim 348127232 ps) 1320 8
      380463846605293753166 380464387175735215902 21618636939365 21618640894903 p0117
      382765784772863221755 382766326455545896377 21625280531955 21625284491589 = true := by decide +kernel

end Psi094.Billion.Chunks.C0117
