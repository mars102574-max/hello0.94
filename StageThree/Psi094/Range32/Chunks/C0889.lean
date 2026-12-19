import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0889
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2938109952,2940207104]. -/
theorem ok :
    finalOK (runWide bank 1401 ⟨3230492255649537613837,3230493934160427831937,23970485444174,23970494462369,p0889,true⟩)
      3232802580844962030763 3232804260349526335331 23971269966806 23971278989097 = true := by decide +kernel

end Psi094.Range32.Chunks.C0889
