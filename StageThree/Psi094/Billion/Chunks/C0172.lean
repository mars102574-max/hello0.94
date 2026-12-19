import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0172

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (461373440, 463470592]. -/
theorem ok :
    checkFast (trim 463470592 ps) 1760 8
      507286479074551723683 507287076467516537088 21934946610381 21934950791199 p0172
      509594754841056451104 509595353228596577852 21939933064456 21939937249370 = true := by decide +kernel

end Psi094.Billion.Chunks.C0172
