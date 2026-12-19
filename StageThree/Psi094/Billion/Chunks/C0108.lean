import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0108

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (327155712, 329252864]. -/
theorem ok :
    checkFast (trim 329252864 ps) 1248 8
      359710220230148824112 359710750570445842000 21556965937107 21556969855781 p0108
      362014539213454834069 362015070706305379477 21563991592271 21563995515041 = true := by decide +kernel

end Psi094.Billion.Chunks.C0108
