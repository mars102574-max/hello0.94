import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0360

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (855638016, 857735168]. -/
theorem ok :
    checkFast (trim 857735168 ps) 3264 8
      940791258394640068902 940792041657814653509 22614048176879 22614053127745 p0360
      943094455131977507448 943095239378134127794 22616739758741 22616744713703 = true := by decide +kernel

end Psi094.Billion.Chunks.C0360
