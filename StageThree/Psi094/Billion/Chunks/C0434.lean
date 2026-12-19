import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0434

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (1010827264, 1012924416]. -/
theorem ok :
    checkFast (trim 1012924416 ps) 3856 8
      1111417082112841141751 1111417960522757973816 22797311260865 22797316514835 p0434
      1113726382501189525226 1113727262100700265777 22799590039946 22799595298012 = true := by decide +kernel

end Psi094.Billion.Chunks.C0434
