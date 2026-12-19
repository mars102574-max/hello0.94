import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0879
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2917138432,2919235584]. -/
theorem ok :
    finalOK (runWide bank 1391 ⟨3207429595832465567376,3207431264147383875916,23962609275536,23962618252771,p0879,true⟩)
      3209736282534543077865 3209737951891923240601 23963399436153 23963408417484 = true := by decide +kernel

end Psi094.Range32.Chunks.C0879
