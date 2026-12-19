import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0010

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (121634816, 123731968]. -/
theorem ok :
    checkSieveChunk1e8 (trim 123731968 ps) 464 8
      133735634685905940440 133735960398820775811 20469095042977 20469098560243 p0010
      136041546350657978151 136041874573453263493 20487890569205 20487894090567 = true := by decide +kernel

end Psi094.Billion.Chunks.C0010
