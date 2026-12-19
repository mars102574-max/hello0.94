import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0171

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (459276288, 461373440]. -/
theorem ok :
    checkFast (trim 461373440 ps) 1752 8
      504982256664899377694 504982853099897095686 21929937438784 21929941615506 p0171
      507286479074551723683 507287076467516537088 21934946610381 21934950791199 = true := by decide +kernel

end Psi094.Billion.Chunks.C0171
