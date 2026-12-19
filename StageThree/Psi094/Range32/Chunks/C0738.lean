import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0738
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2621440000,2623537152]. -/
theorem ok :
    finalOK (runWide bank 1250 ⟨2882326973383365409512,2882328502502162023044,23845094492080,23845102891779,p0738,true⟩)
      2884630380326068480279 2884631910394539384268 23845973747506 23845982151301 = true := by decide +kernel

end Psi094.Range32.Chunks.C0738
