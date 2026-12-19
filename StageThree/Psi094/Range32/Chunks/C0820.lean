import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0820
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2793406464,2795503616]. -/
theorem ok :
    finalOK (runWide bank 1332 ⟨3071379396205654107187,3071381004950079065880,23914955101261,23914963836832,p0820,true⟩)
      3073684431062011149281 3073686040803958476526 23915780248481 23915788988148 = true := by decide +kernel

end Psi094.Range32.Chunks.C0820
