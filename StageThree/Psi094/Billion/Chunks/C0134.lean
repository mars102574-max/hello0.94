import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0134

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (381681664, 383778816]. -/
theorem ok :
    checkFast (trim 383778816 ps) 1456 8
      419671822227302922690 419672381253753650900 21726456348620 21726460373790 p0134
      421977221185837209049 421977781266459328565 21732481083134 21732485112400 = true := by decide +kernel

end Psi094.Billion.Chunks.C0134
