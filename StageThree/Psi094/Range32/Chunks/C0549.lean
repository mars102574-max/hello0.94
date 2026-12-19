import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0549
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2225078272,2227175424]. -/
theorem ok :
    finalOK (runWide bank 1061 ⟨2446481137932780787759,2446482496268043406025,23664850098291,23664857723846,p0549,true⟩)
      2448787079477727238884 2448788438665089975087 23665885905637 23665893535288 = true := by decide +kernel

end Psi094.Range32.Chunks.C0549
