import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0119

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (350224384, 352321536]. -/
theorem ok :
    checkFast (trim 352321536 ps) 1336 8
      385075458276644918268 385076001071664331880 21631884223517 21631888187247 p0119
      387376958484998275541 387377502384380461316 21638448489678 21638452457504 = true := by decide +kernel

end Psi094.Billion.Chunks.C0119
