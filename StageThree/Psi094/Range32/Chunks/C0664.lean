import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0664
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2466250752,2468347904]. -/
theorem ok :
    finalOK (runWide bank 1176 ⟨2711658715354873153639,2711660175677706086723,23777997285253,23778005381848,p0664,true⟩)
      2713962705892052231477 2713964167165839343702 23778931844657 23778939945348 = true := by decide +kernel

end Psi094.Range32.Chunks.C0664
