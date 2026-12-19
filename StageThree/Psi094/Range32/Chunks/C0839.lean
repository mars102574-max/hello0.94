import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0839
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2833252352,2835349504]. -/
theorem ok :
    finalOK (runWide bank 1351 ⟨3115198421271588967029,3115200049047390947824,23930527976767,23930536790162,p0839,true⟩)
      3117503963369515265042 3117505592196631063743 23931341523653 23931350341144 = true := by decide +kernel

end Psi094.Range32.Chunks.C0839
