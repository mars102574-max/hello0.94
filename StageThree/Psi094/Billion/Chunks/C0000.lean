import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0000

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (100663296, 102760448]. -/
theorem ok :
    checkSieveChunk1e8 (trim 102760448 ps) 384 8
      110677382439060275836 110677682547234903985 20261021288583 20261024756697 p0000
      112987428060673344599 112987731223144783061 20283692432591 20283695904801 = true := by decide +kernel

end Psi094.Billion.Chunks.C0000
