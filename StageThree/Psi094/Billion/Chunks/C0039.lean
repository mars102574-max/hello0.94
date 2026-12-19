import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0039

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (182452224, 184549376]. -/
theorem ok :
    checkSieveChunk1e8 (trim 184549376 ps) 696 8
      200609478732274925132 200609870756285152558 20914908584685 20914912220735 p0039
      202916508977140498784 202916903056237017734 20927474566575 20927478206721 = true := by decide +kernel

end Psi094.Billion.Chunks.C0039
