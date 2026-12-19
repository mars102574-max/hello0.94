import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0183
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1457520640,1459617792]. -/
theorem ok :
    finalOK (runWide bank 695 ⟨1602551576438480689182,1602552639806595492879,23199696584368,23199702710786,p0183,true⟩)
      1604862252106876955142 1604863316239933309748 23201277475953 23201283606467 = true := by decide +kernel

end Psi094.Range32.Chunks.C0183
