import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0028

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (159383552, 161480704]. -/
theorem ok :
    checkSieveChunk1e8 (trim 161480704 ps) 608 8
      175240624447601648337 175240992705821889155 20766282366618 20766285957612 p0028
      177546572969955326376 177546943405209716768 20780655270244 20780658865334 = true := by decide +kernel

end Psi094.Billion.Chunks.C0028
