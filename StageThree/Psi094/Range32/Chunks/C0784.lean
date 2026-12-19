import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0784
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2717908992,2720006144]. -/
theorem ok :
    finalOK (runWide bank 1296 ⟨2988390593256422632267,2988392166738655644449,23884829691541,23884838279656,p0784,true⟩)
      2990697765443194935649 2990699339902466768553 23885677750760 23885686342971 = true := by decide +kernel

end Psi094.Range32.Chunks.C0784
