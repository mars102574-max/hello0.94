import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0285

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (698351616, 700448768]. -/
theorem ok :
    checkFast (trim 700448768 ps) 2664 8
      767849520121399782867 767850224066379283913 22390710380209 22390715023875 p0285
      770155865735678443930 770156570647032078655 22394007267288 22394011915050 = true := by decide +kernel

end Psi094.Billion.Chunks.C0285
