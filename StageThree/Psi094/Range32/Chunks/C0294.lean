import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0294
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1690304512,1692401664]. -/
theorem ok :
    finalOK (runWide bank 806 ⟨1858513200605669605615,1858514349784045539294,23362613100321,23362619681396,p0294,true⟩)
      1860818550188991882974 1860819700150638136562 23363976411378 23363982996549 = true := by decide +kernel

end Psi094.Range32.Chunks.C0294
