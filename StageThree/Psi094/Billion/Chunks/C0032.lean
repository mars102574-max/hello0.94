import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0032

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (167772160, 169869312]. -/
theorem ok :
    checkSieveChunk1e8 (trim 169869312 ps) 640 8
      184465509851205557773 184465886808905498801 20822679931973 20822683539351 p0032
      186773972524143842041 186774351715272139404 20836338635108 20836342246582 = true := by decide +kernel

end Psi094.Billion.Chunks.C0032
