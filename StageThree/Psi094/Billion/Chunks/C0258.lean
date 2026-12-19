import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0258

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (641728512, 643825664]. -/
theorem ok :
    checkFast (trim 643825664 ps) 2448 8
      705593764062821042776 705594442051898542448 22297738604537 22297743137611 p0258
      707895707630423633584 707896386658197405662 22301325919387 22301330456557 = true := by decide +kernel

end Psi094.Billion.Chunks.C0258
