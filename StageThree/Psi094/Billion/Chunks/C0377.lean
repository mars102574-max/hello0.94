import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0377

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (891289600, 893386752]. -/
theorem ok :
    checkFast (trim 893386752 ps) 3400 8
      979972575359637924029 979973378149248242861 22658932398554 22658937419052 p0377
      982281255678240677764 982282059868031125817 22661516444232 22661521468826 = true := by decide +kernel

end Psi094.Billion.Chunks.C0377
