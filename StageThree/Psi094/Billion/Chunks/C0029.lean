import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0029

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (161480704, 163577856]. -/
theorem ok :
    checkSieveChunk1e8 (trim 163577856 ps) 616 8
      177546572969955326376 177546943405209716768 20780655270244 20780658865334 p0029
      179854737227854043584 179855109878938013526 20794842711832 20794846311018 = true := by decide +kernel

end Psi094.Billion.Chunks.C0029
