import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0322
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1749024768,1751121920]. -/
theorem ok :
    finalOK (runWide bank 834 ⟨1923068856372528088745,1923070027591920418146,23400160999092,23400167694855,p0322,true⟩)
      1925378037436004754933 1925379209444916486023 23401478566816 23401485266675 = true := by decide +kernel

end Psi094.Range32.Chunks.C0322
