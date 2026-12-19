import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0424

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (989855744, 991952896]. -/
theorem ok :
    checkFast (trim 991952896 ps) 3776 8
      1088356925422607092459 1088357789245599794219 22774259880820 22774265093830 p0424
      1090662898533964732437 1090663764128596301198 22776586888222 22776592105328 = true := by decide +kernel

end Psi094.Billion.Chunks.C0424
