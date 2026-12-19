import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0158
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1405091840,1407188992]. -/
theorem ok :
    finalOK (runWide bank 670 ⟨1544905372580239368143,1544906416917245896925,23159416989744,23159423013762,p0158,true⟩)
      1547212884877679835013 1547213929975209135041 23161056826009 23161062854123 = true := by decide +kernel

end Psi094.Range32.Chunks.C0158
