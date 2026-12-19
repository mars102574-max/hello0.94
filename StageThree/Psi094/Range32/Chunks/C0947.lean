import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0947
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3059744768,3061841920]. -/
theorem ok :
    finalOK (runWide bank 1459 ⟨3364215809717286312860,3364217549060423800176,24015087002410,24015096258173,p0947,true⟩)
      3366517283592093799331 3366519024016533241840 24015840348285 24015849608144 = true := by decide +kernel

end Psi094.Range32.Chunks.C0947
