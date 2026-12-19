import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0819
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2791309312,2793406464]. -/
theorem ok :
    finalOK (runWide bank 1331 ⟨3069073568051158432274,3069075175837075984647,23914129334324,23914138065799,p0819,true⟩)
      3071379396205654107187 3071381004950079065880 23914955101261 23914963836832 = true := by decide +kernel

end Psi094.Range32.Chunks.C0819
