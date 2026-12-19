import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0058

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (222298112, 224395264]. -/
theorem ok :
    checkSieveChunk1e8 (trim 224395264 ps) 848 8
      244415286981101369671 244415722084117062150 21132096150134 21132099864008 p0058
      246725734007772186110 246726171507823954639 21142420276745 21142423994715 = true := by decide +kernel

end Psi094.Billion.Chunks.C0058
