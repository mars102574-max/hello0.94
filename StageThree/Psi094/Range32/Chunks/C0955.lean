import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0955
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3076521984,3078619136]. -/
theorem ok :
    finalOK (runWide bank 1467 ⟨3382677483061355414794,3382679230914386826020,24021099365989,24021108654520,p0955,true⟩)
      3384982480400152987911 3384984229279016929605 24021848605021 24021857897648 = true := by decide +kernel

end Psi094.Range32.Chunks.C0955
