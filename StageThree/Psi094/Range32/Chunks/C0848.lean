import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0848
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2852126720,2854223872]. -/
theorem ok :
    finalOK (runWide bank 1360 ⟨3135946867831619514134,3135948504629339067079,23937828318597,23937837168856,p0848,true⟩)
      3138259001776661251574 3138260639635534573214 23938636483678 23938645338033 = true := by decide +kernel

end Psi094.Range32.Chunks.C0848
