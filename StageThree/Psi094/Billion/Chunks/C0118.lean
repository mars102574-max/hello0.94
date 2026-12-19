import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0118

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (348127232, 350224384]. -/
theorem ok :
    checkFast (trim 350224384 ps) 1328 8
      382765784772863221755 382766326455545896377 21625280531955 21625284491589 p0118
      385075458276644918268 385076001071664331880 21631884223517 21631888187247 = true := by decide +kernel

end Psi094.Billion.Chunks.C0118
