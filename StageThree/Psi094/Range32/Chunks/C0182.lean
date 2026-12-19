import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0182
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1455423488,1457520640]. -/
theorem ok :
    finalOK (runWide bank 694 ⟨1600246289733155286288,1600247352338459577972,23198113416477,23198119538799,p0182,true⟩)
      1602551576438480689182 1602552639806595492879 23199696584368 23199702710786 = true := by decide +kernel

end Psi094.Range32.Chunks.C0182
