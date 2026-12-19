import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0191

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (501219328, 503316480]. -/
theorem ok :
    checkFast (trim 503316480 ps) 1912 8
      551102434677450089509 551103050207486953331 22026025722736 22026029981378 p0191
      553401156149445612560 553401772612010927660 22030616589745 22030620852483 = true := by decide +kernel

end Psi094.Billion.Chunks.C0191
