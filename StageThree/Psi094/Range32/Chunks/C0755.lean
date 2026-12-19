import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0755
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2657091584,2659188736]. -/
theorem ok :
    finalOK (runWide bank 1267 ⟨2921516826383638640458,2921518371895288789233,23859947042261,23859955511592,p0755,true⟩)
      2923822097078691323088 2923823643550067640216 23860814504875 23860822978302 = true := by decide +kernel

end Psi094.Range32.Chunks.C0755
