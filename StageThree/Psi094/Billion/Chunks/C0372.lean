import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0372

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (880803840, 882900992]. -/
theorem ok :
    checkFast (trim 882900992 ps) 3360 8
      968447296352789118195 968448093493378784786 22645920282757 22645925282775 p0372
      970756939839511765688 970757737869965901924 22648535054423 22648540058537 = true := by decide +kernel

end Psi094.Billion.Chunks.C0372
