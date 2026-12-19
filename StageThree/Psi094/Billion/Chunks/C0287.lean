import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0287

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (702545920, 704643072]. -/
theorem ok :
    checkFast (trim 704643072 ps) 2680 8
      772464857274963636183 772465563155903514934 22397294298159 22397298950017 p0287
      774772753904047289531 774773460674979133082 22400571531561 22400576187515 = true := by decide +kernel

end Psi094.Billion.Chunks.C0287
