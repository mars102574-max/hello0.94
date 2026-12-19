import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0680
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2499805184,2501902336]. -/
theorem ok :
    finalOK (runWide bank 1192 ⟨2748548807803320504910,2748550282889683194183,23792855741757,23792863903888,p0680,true⟩)
      2750852583722197191768 2750854059707247293656 23793777761962 23793785928189 = true := by decide +kernel

end Psi094.Range32.Chunks.C0680
