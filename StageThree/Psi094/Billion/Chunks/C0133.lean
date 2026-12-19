import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0133

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (379584512, 381681664]. -/
theorem ok :
    checkFast (trim 381681664 ps) 1448 8
      417361220961054430762 417361778928561283406 21720398419629 21720402440703 p0133
      419671822227302922690 419672381253753650900 21726456348620 21726460373790 = true := by decide +kernel

end Psi094.Billion.Chunks.C0133
