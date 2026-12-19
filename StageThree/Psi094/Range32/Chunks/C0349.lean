import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0349
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1805647872,1807745024]. -/
theorem ok :
    finalOK (runWide bank 861 ⟨1985341958457838811840,1985343151138067389613,23435192602370,23435199408725,p0349,true⟩)
      1987649848721460345473 1987651042199174556194 23436468876509 23436475686960 = true := by decide +kernel

end Psi094.Range32.Chunks.C0349
