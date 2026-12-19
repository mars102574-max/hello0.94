import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0840
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2835349504,2837446656]. -/
theorem ok :
    finalOK (runWide bank 1352 ⟨3117503963369515265042,3117505592196631063743,23931341523653,23931350341144,p0840,true⟩)
      3119807501768696541668 3119809131563242659207 23932154469022 23932163290609 = true := by decide +kernel

end Psi094.Range32.Chunks.C0840
