import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0482
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2084569088,2086666240]. -/
theorem ok :
    finalOK (runWide bank 994 ⟨2292003413237948428695,2292004714636225327116,23593129166622,23593136517745,p0482,true⟩)
      2294304198198704245899 2294305500445728085677 23594234757082 23594242112301 = true := by decide +kernel

end Psi094.Range32.Chunks.C0482
