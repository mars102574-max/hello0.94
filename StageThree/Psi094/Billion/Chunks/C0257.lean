import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0257

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (639631360, 641728512]. -/
theorem ok :
    checkFast (trim 641728512 ps) 2440 8
      703284161336651530552 703284838371325018168 22294139547189 22294144076167 p0257
      705593764062821042776 705594442051898542448 22297738604537 22297743137611 = true := by decide +kernel

end Psi094.Billion.Chunks.C0257
