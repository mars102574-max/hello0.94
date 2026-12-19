import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0739
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2623537152,2625634304]. -/
theorem ok :
    finalOK (runWide bank 1251 ⟨2884630380326068480279,2884631910394539384268,23845973747506,23845982151301,p0739,true⟩)
      2886936376109333908610 2886937907129069107478 23846852300374 23846860708265 = true := by decide +kernel

end Psi094.Range32.Chunks.C0739
