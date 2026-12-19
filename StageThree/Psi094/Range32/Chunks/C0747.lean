import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0747
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2640314368,2642411520]. -/
theorem ok :
    finalOK (runWide bank 1259 ⟨2903069125261564169601,2903070662927571454277,23852982592557,23852991029120,p0747,true⟩)
      2905375846303105979059 2905377384867602388678 23853855565075 23853864005734 = true := by decide +kernel

end Psi094.Range32.Chunks.C0747
