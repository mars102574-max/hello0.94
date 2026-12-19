import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0764
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2675965952,2678063104]. -/
theorem ok :
    finalOK (runWide bank 1276 ⟨2942265949738534716851,2942267503938768928912,23867729677309,23867738183504,p0764,true⟩)
      2944570933776231267171 2944572488910293735669 23868591023834 23868599534125 = true := by decide +kernel

end Psi094.Range32.Chunks.C0764
