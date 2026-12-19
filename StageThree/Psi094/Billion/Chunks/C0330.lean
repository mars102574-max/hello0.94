import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0330

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (792723456, 794820608]. -/
theorem ok :
    checkFast (trim 794820608 ps) 3024 8
      871606802782324057058 871607552178904640108 22530075263217 22530080091203 p0330
      873910617317524627897 873911367719270119948 22532980181457 22532985013539 = true := by decide +kernel

end Psi094.Billion.Chunks.C0330
