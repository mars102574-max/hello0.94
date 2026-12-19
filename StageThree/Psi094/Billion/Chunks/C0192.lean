import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0192

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (503316480, 505413632]. -/
theorem ok :
    checkFast (trim 505413632 ps) 1920 8
      553401156149445612560 553401772612010927660 22030616589745 22030620852483 p0192
      555703230458972146154 555703847859562482640 22035188367764 22035192634598 = true := by decide +kernel

end Psi094.Billion.Chunks.C0192
