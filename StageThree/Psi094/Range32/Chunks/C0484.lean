import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0484
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2088763392,2090860544]. -/
theorem ok :
    finalOK (runWide bank 996 ⟨2296612782892080989803,2296614085977797985038,23595339236956,23595346596271,p0484,true⟩)
      2298921605384264094849 2298922909302390826019 23596442608462 23596449971873 = true := by decide +kernel

end Psi094.Range32.Chunks.C0484
