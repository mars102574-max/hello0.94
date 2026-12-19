import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0836
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2826960896,2829058048]. -/
theorem ok :
    finalOK (runWide bank 1348 ⟨3108282313747658935949,3108283938540833035375,23928083718102,23928092519209,p0836,true⟩)
      3110588469865878537876 3110590095666852439596 23928899074884 23928907880087 = true := by decide +kernel

end Psi094.Range32.Chunks.C0836
