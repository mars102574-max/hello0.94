import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0042

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (188743680, 190840832]. -/
theorem ok :
    checkSieveChunk1e8 (trim 190840832 ps) 720 8
      207529115765305857360 207529514348983136634 20952183728780 20952187377118 p0042
      209835425200289774786 209835825965921020955 20964333150115 20964336802549 = true := by decide +kernel

end Psi094.Billion.Chunks.C0042
