import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0783
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2715811840,2717908992]. -/
theorem ok :
    finalOK (runWide bank 1295 ⟨2986084291197082495067,2986085863703281595747,23883980977711,23883989561730,p0783,true⟩)
      2988390593256422632267 2988392166738655644449 23884829691541 23884838279656 = true := by decide +kernel

end Psi094.Range32.Chunks.C0783
