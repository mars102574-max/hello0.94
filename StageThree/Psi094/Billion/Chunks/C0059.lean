import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0059

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (224395264, 226492416]. -/
theorem ok :
    checkSieveChunk1e8 (trim 226492416 ps) 856 8
      246725734007772186110 246726171507823954639 21142420276745 21142423994715 p0059
      249028383981365235141 249028823501907836285 21152648363540 21152652085606 = true := by decide +kernel

end Psi094.Billion.Chunks.C0059
