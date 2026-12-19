import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0009

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (119537664, 121634816]. -/
theorem ok :
    checkSieveChunk1e8 (trim 121634816 ps) 456 8
      131430191479445862182 131430514655485221030 20449972621701 20449976134871 p0009
      133735634685905940440 133735960398820775811 20469095042977 20469098560243 = true := by decide +kernel

end Psi094.Billion.Chunks.C0009
