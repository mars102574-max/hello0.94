import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0304
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1711276032,1713373184]. -/
theorem ok :
    finalOK (runWide bank 816 ⟨1881577259318019447549,1881578416351433183106,23376170734641,23376177356676,p0304,true⟩)
      1883881222660121818071 1883882380479930133529 23377517348655 23377523974786 = true := by decide +kernel

end Psi094.Range32.Chunks.C0304
