import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0225

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (572522496, 574619648]. -/
theorem ok :
    checkFast (trim 574619648 ps) 2184 8
      629489614484727440274 629490261813822479628 22172269762001 22172274159907 p0225
      631793643713361641885 631794291945099384109 22176289916478 22176294318480 = true := by decide +kernel

end Psi094.Billion.Chunks.C0225
