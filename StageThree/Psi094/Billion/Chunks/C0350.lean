import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0350

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (834666496, 836763648]. -/
theorem ok :
    checkFast (trim 836763648 ps) 3184 8
      917730790715501208574 917731562423952223749 22586763633137 22586768543043 p0350
      920036780259870636143 920037553026596901921 22589522758127 22589527672129 = true := by decide +kernel

end Psi094.Billion.Chunks.C0350
