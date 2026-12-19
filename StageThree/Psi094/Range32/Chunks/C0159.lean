import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0159
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1407188992,1409286144]. -/
theorem ok :
    finalOK (runWide bank 671 ⟨1547212884877679835013,1547213929975209135041,23161056826009,23161062854123,p0159,true⟩)
      1549518545319221326160 1549519591176557013773 23162694220239 23162700252449 = true := by decide +kernel

end Psi094.Range32.Chunks.C0159
