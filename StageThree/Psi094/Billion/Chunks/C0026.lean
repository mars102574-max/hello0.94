import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0026

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (155189248, 157286400]. -/
theorem ok :
    checkSieveChunk1e8 (trim 157286400 ps) 592 8
      170629876510004091030 170630240330134488094 20736960322949 20736963905751 p0026
      172937280724829320142 172937646779310126861 20751719087829 20751722674727 = true := by decide +kernel

end Psi094.Billion.Chunks.C0026
