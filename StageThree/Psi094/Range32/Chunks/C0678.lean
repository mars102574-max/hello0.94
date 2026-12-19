import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0678
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2495610880,2497708032]. -/
theorem ok :
    finalOK (runWide bank 1190 ⟨2743944557272501500357,2743946030542873369616,23791009378553,23791017532492,p0678,true⟩)
      2746245085488695452100 2746246559655735717233 23791932947722 23791941105757 = true := by decide +kernel

end Psi094.Range32.Chunks.C0678
