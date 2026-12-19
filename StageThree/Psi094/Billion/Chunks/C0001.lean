import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0001

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (102760448, 104857600]. -/
theorem ok :
    checkSieveChunk1e8 (trim 104857600 ps) 392 8
      112987428060673344599 112987731223144783061 20283692432591 20283695904801 p0001
      115294234917690111159 115294540981641384138 20305905542144 20305909018450 = true := by decide +kernel

end Psi094.Billion.Chunks.C0001
