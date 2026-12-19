import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0345

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (824180736, 826277888]. -/
theorem ok :
    checkFast (trim 826277888 ps) 3144 8
      906202200287877694768 906202966342001050718 22572863185579 22572868075005 p0345
      908504199186127282789 908504966282408790746 22575657369488 22575662263010 = true := by decide +kernel

end Psi094.Billion.Chunks.C0345
