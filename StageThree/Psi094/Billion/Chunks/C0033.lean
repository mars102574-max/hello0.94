import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0033

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (169869312, 171966464]. -/
theorem ok :
    checkSieveChunk1e8 (trim 171966464 ps) 648 8
      186773972524143842041 186774351715272139404 20836338635108 20836342246582 p0033
      189081844646451706298 189082225973966267338 20849829742531 20849833358101 = true := by decide +kernel

end Psi094.Billion.Chunks.C0033
