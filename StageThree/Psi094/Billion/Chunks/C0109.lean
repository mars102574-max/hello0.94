import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0109

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (329252864, 331350016]. -/
theorem ok :
    checkFast (trim 331350016 ps) 1256 8
      362014539213454834069 362015070706305379477 21563991592271 21563995515041 p0109
      364319775793921759160 364320308439230476127 21570972639508 21570976566374 = true := by decide +kernel

end Psi094.Billion.Chunks.C0109
