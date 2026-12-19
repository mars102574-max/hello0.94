import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0851
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2858418176,2860515328]. -/
theorem ok :
    finalOK (runWide bank 1363 ⟨3142871905101585631191,3142873544950000011028,23940251033950,23940259896497,p0851,true⟩)
      3145174409432537447993 3145176050253108626818 23941057420883 23941066287526 = true := by decide +kernel

end Psi094.Range32.Chunks.C0851
