import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0378

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (893386752, 895483904]. -/
theorem ok :
    checkFast (trim 895483904 ps) 3408 8
      982281255678240677764 982282059868031125817 22661516444232 22661521468826 p0378
      984583119808968693318 984583925021405786911 22664094431163 22664099459853 = true := by decide +kernel

end Psi094.Billion.Chunks.C0378
