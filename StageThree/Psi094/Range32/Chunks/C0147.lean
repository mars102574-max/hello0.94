import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0147
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1382023168,1384120320]. -/
theorem ok :
    finalOK (runWide bank 659 ⟨1519549743005523296550,1519550778978442807364,23141215504739,23141221483701,p0147,true⟩)
      1521853047848716231508 1521854084579314507222 23142882692438 23142888675496 = true := by decide +kernel

end Psi094.Range32.Chunks.C0147
