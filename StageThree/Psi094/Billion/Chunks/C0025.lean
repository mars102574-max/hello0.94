import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0025

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (153092096, 155189248]. -/
theorem ok :
    checkSieveChunk1e8 (trim 155189248 ps) 584 8
      168323668859990904664 168324030442920441970 20722000752374 20722004331080 p0025
      170629876510004091030 170630240330134488094 20736960322949 20736963905751 = true := by decide +kernel

end Psi094.Billion.Chunks.C0025
