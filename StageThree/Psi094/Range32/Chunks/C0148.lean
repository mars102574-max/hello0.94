import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0148
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1384120320,1386217472]. -/
theorem ok :
    finalOK (runWide bank 660 ⟨1521853047848716231508,1521854084579314507222,23142882692438,23142888675496,p0148,true⟩)
      1524161448307417497380 1524162485797307604468 23144547355997 23144553343151 = true := by decide +kernel

end Psi094.Range32.Chunks.C0148
