import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0371

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (878706688, 880803840]. -/
theorem ok :
    checkFast (trim 880803840 ps) 3352 8
      966144011737397026988 966144807752954853170 22643299278005 22643304273927 p0371
      968447296352789118195 968448093493378784786 22645920282757 22645925282775 = true := by decide +kernel

end Psi094.Billion.Chunks.C0371
