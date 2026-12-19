import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0041

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (186646528, 188743680]. -/
theorem ok :
    checkSieveChunk1e8 (trim 188743680 ps) 712 8
      205225114277873465567 205225510467140124385 20939898556897 20939902201139 p0041
      207529115765305857360 207529514348983136634 20952183728780 20952187377118 = true := by decide +kernel

end Psi094.Billion.Chunks.C0041
