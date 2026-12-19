import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0002

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (104857600, 106954752]. -/
theorem ok :
    checkSieveChunk1e8 (trim 106954752 ps) 400 8
      115294234917690111159 115294540981641384138 20305905542144 20305909018450 p0002
      117597298093544455406 117597606979668122077 20327678759057 20327682239459 = true := by decide +kernel

end Psi094.Billion.Chunks.C0002
