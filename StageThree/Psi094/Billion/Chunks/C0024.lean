import Psi094.Billion.Data

namespace Psi094.Billion.Chunks.C0024

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (150994944, 153092096]. -/
theorem ok :
    checkSieveChunk1e8 (trim 153092096 ps) 576 8
      166018991519159832752 166019350931205840782 20706834836310 20706838410920 p0024
      168323668859990904664 168324030442920441970 20722000752374 20722004331080 = true := by decide +kernel

end Psi094.Billion.Chunks.C0024
