import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0718
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2579496960,2581594112]. -/
theorem ok :
    finalOK (runWide bank 1230 ⟨2836209020242686688900,2836210530561630667081,23827360093303,23827368411082,p0718,true⟩)
      2838516850484041618731 2838518361718454604542 23828253639813 23828261961688 = true := by decide +kernel

end Psi094.Range32.Chunks.C0718
