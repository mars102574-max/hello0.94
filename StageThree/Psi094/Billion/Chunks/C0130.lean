import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0130

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (373293056, 375390208]. -/
theorem ok :
    checkFast (trim 375390208 ps) 1424 8
      410428277528596310743 410428832297418633046 21702021759768 21702025768554 p0130
      412741547622693521953 412742103460676878024 21708181502816 21708185515698 = true := by decide +kernel

end Psi094.Billion.Chunks.C0130
