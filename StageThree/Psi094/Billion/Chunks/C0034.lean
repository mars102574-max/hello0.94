import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0034

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (171966464, 174063616]. -/
theorem ok :
    checkSieveChunk1e8 (trim 174063616 ps) 656 8
      189081844646451706298 189082225973966267338 20849829742531 20849833358101 p0034
      191389310699676252133 191389694238713179247 20863157317350 20863160937016 = true := by decide +kernel

end Psi094.Billion.Chunks.C0034
