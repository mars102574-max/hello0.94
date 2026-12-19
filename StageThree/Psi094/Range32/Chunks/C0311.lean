import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0311
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1725956096,1728053248]. -/
theorem ok :
    finalOK (runWide bank 823 ⟨1897715988383657781948,1897717150925348026811,23385562581010,23385569231717,p0311,true⟩)
      1900022209623607136413 1900023372951349908751 23386897748353 23386904403156 = true := by decide +kernel

end Psi094.Range32.Chunks.C0311
