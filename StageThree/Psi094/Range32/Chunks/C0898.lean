import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0898
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2956984320,2959081472]. -/
theorem ok :
    finalOK (runWide bank 1410 ⟨3251239266735218492446,3251240954629529786777,23977526077059,23977535132118,p0898,true⟩)
      3253547644663143338231 3253549333502677683608 23978305593856 23978314653011 = true := by decide +kernel

end Psi094.Range32.Chunks.C0898
