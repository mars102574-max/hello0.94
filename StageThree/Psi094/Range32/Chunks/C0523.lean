import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0523
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2170552320,2172649472]. -/
theorem ok :
    finalOK (runWide bank 1035 ⟨2386544640586548111135,2386545976630826254323,23637570792662,23637578311721,p0523,true⟩)
      2388845998712847008096 2388847335607744093341 23638632607805 23638640130960 = true := by decide +kernel

end Psi094.Range32.Chunks.C0523
