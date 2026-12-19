import Psi094.Billion.Data
import Psi094.Billion.Fast

namespace Psi094.Billion.Chunks.C0399

open Buthe.Opt.Stage3MidRangeKernel Buthe.Opt.MidRange1e8.SieveKernel
set_option maxHeartbeats 0
set_option maxRecDepth 262144

open Psi094.Billion.Data

/-- Exact kernel check on (937426944, 939524096]. -/
theorem ok :
    checkFast (trim 939524096 ps) 3576 8
      1030706870399631236373 1030707700244368362336 22714424079737 22714429190347 p0399
      1033010100899109978513 1033010932135760045941 22716881088057 22716886202763 = true := by decide +kernel

end Psi094.Billion.Chunks.C0399
