import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0349

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (832569344, 834666496]. -/
theorem ok :
    checkFast (trim 834666496 ps) 3176 8
      915420682960768495594 915421453384724314497 22583997566924 22584002472734 p0349
      917730790715501208574 917731562423952223749 22586763633137 22586768543043 = true := by decide +kernel

end Psi094.Billion.Chunks.C0349
