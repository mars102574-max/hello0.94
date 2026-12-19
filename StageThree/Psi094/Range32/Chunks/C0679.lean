import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0679
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2497708032,2499805184]. -/
theorem ok :
    finalOK (runWide bank 1191 ⟨2746245085488695452100,2746246559655735717233,23791932947722,23791941105757,p0679,true⟩)
      2748548807803320504910 2748550282889683194183 23792855741757 23792863903888 = true := by decide +kernel

end Psi094.Range32.Chunks.C0679
