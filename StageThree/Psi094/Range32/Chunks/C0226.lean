import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0226
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1547698176,1549795328]. -/
theorem ok :
    finalOK (runWide bank 738 ⟨1701724971931055789206,1701726068283099270870,23265702348413,23265708650960,p0226,true⟩)
      1704028629348450205628 1704029726470459988982 23267191191516 23267197498159 = true := by decide +kernel

end Psi094.Range32.Chunks.C0226
