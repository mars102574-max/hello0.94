import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0286

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (700448768, 702545920]. -/
theorem ok :
    checkFast (trim 702545920 ps) 2672 8
      770155865735678443930 770156570647032078655 22394007267288 22394011915050 p0286
      772464857274963636183 772465563155903514934 22397294298159 22397298950017 = true := by decide +kernel

end Psi094.Billion.Chunks.C0286
