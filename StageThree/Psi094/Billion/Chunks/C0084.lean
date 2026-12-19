import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0084

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (276824064, 278921216]. -/
theorem ok :
    checkFast (trim 278921216 ps) 1056 8
      304373464907871141377 304373965904522333778 21373288077428 21373291897798 p0084
      306676869014861466135 306677371298083222710 21381586315901 21381590140367 = true := by decide +kernel

end Psi094.Billion.Chunks.C0084
