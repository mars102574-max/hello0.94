import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0335

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (803209216, 805306368]. -/
theorem ok :
    checkFast (trim 805306368 ps) 3064 8
      883134880609245894690 883135635179447332605 22544523708918 22544528557384 p0335
      885445412847558697573 885446168358187054091 22547390753227 22547395605789 = true := by decide +kernel

end Psi094.Billion.Chunks.C0335
