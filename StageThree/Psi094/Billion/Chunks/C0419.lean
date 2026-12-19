import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0419

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (979369984, 981467136]. -/
theorem ok :
    checkFast (trim 981467136 ps) 3736 8
      1076823312719971842606 1076824170449962286081 22762550391993 22762555584523 p0419
      1079127297491552247834 1079128156738822757642 22764902287276 22764907483902 = true := by decide +kernel

end Psi094.Billion.Chunks.C0419
