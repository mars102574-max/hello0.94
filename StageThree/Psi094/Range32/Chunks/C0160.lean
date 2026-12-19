import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0160
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1409286144,1411383296]. -/
theorem ok :
    finalOK (runWide bank 672 ⟨1549518545319221326160,1549519591176557013773,23162694220239,23162700252449,p0160,true⟩)
      1551820511805646305275 1551821558421819077041 23164329179675 23164335215981 = true := by decide +kernel

end Psi094.Range32.Chunks.C0160
