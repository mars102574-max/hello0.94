import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0483
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2086666240,2088763392]. -/
theorem ok :
    finalOK (runWide bank 995 ⟨2294304198198704245899,2294305500445728085677,23594234757082,23594242112301,p0483,true⟩)
      2296612782892080989803 2296614085977797985038 23595339236956 23595346596271 = true := by decide +kernel

end Psi094.Range32.Chunks.C0483
