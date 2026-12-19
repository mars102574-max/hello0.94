import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0852
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2860515328,2862612480]. -/
theorem ok :
    finalOK (runWide bank 1364 ⟨3145174409432537447993,3145176050253108626818,23941057420883,23941066287526,p0852,true⟩)
      3147488076162396379017 3147489717960136916235 23941863216835 23941872087574 = true := by decide +kernel

end Psi094.Range32.Chunks.C0852
