import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0698
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2537553920,2539651072]. -/
theorem ok :
    finalOK (runWide bank 1210 ⟨2790072253070585253561,2790073744834081088938,23809334952827,23809343188686,p0698,true⟩)
      2792379981025073629910 2792381473741829204802 23810243262646 23810251502601 = true := by decide +kernel

end Psi094.Range32.Chunks.C0698
