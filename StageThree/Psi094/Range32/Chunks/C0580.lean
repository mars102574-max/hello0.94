import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0580
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2290089984,2292187136]. -/
theorem ok :
    finalOK (runWide bank 1092 ⟨2517995901905775729514,2517997287211490660055,23696514888104,23696522640635,p0580,true⟩)
      2520301076775306303211 2520302462955718996242 23697521304029 23697529060656 = true := by decide +kernel

end Psi094.Range32.Chunks.C0580
