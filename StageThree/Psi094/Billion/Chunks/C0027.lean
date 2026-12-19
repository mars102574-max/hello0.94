import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0027

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (157286400, 159383552]. -/
theorem ok :
    checkSieveChunk1e8 (trim 159383552 ps) 600 8
      172937280724829320142 172937646779310126861 20751719087829 20751722674727 p0027
      175240624447601648337 175240992705821889155 20766282366618 20766285957612 = true := by decide +kernel

end Psi094.Billion.Chunks.C0027
