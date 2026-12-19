import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0806
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2764046336,2766143488]. -/
theorem ok :
    finalOK (runWide bank 1318 ⟨3039091624484612790886,3039093219509386833597,23903337543411,23903346221638,p0806,true⟩)
      3041392910581877068005 3041394506594199512285 23904171452182 23904180134505 = true := by decide +kernel

end Psi094.Range32.Chunks.C0806
