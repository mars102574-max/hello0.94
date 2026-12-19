import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0003

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (106954752, 109051904]. -/
theorem ok :
    checkSieveChunk1e8 (trim 109051904 ps) 408 8
      117597298093544455406 117597606979668122077 20327678759057 20327682239459 p0003
      119908306362441481895 119908618024819131089 20349029168177 20349032652675 = true := by decide +kernel

end Psi094.Billion.Chunks.C0003
