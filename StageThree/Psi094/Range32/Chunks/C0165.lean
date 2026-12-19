import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0165
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1419771904,1421869056]. -/
theorem ok :
    finalOK (runWide bank 677 ⟨1561051692297573197504,1561052741957576561979,23170844813578,23170850866268,p0165,true⟩)
      1563356217752387806329 1563357268172593277715 23172467706845 23172473763631 = true := by decide +kernel

end Psi094.Range32.Chunks.C0165
