import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0312
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1728053248,1730150400]. -/
theorem ok :
    finalOK (runWide bank 824 ⟨1900022209623607136413,1900023372951349908751,23386897748353,23386904403156,p0312,true⟩)
      1902326679791940736400 1902327843906804966595 23388231296329 23388237955228 = true := by decide +kernel

end Psi094.Range32.Chunks.C0312
