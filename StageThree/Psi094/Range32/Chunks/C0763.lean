import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0763
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2673868800,2675965952]. -/
theorem ok :
    finalOK (runWide bank 1275 ⟨2939956776700356931675,2939958329904149023600,23866867655485,23866876157584,p0763,true⟩)
      2942265949738534716851 2942267503938768928912 23867729677309 23867738183504 = true := by decide +kernel

end Psi094.Range32.Chunks.C0763
