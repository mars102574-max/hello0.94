import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0129

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (371195904, 373293056]. -/
theorem ok :
    checkFast (trim 373293056 ps) 1416 8
      408124582566221932650 408125136258483793462 21695827313578 21695831318268 p0129
      410428277528596310743 410428832297418633046 21702021759768 21702025768554 = true := by decide +kernel

end Psi094.Billion.Chunks.C0129
