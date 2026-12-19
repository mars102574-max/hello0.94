import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0031

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (165675008, 167772160]. -/
theorem ok :
    checkSieveChunk1e8 (trim 167772160 ps) 632 8
      182156031329594127986 182156406116425924029 20808849416717 20808853019999 p0031
      184465509851205557773 184465886808905498801 20822679931973 20822683539351 = true := by decide +kernel

end Psi094.Billion.Chunks.C0031
