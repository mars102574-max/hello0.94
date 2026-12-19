import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0040

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (184549376, 186646528]. -/
theorem ok :
    checkSieveChunk1e8 (trim 186646528 ps) 704 8
      202916508977140498784 202916903056237017734 20927474566575 20927478206721 p0040
      205225114277873465567 205225510467140124385 20939898556897 20939902201139 = true := by decide +kernel

end Psi094.Billion.Chunks.C0040
