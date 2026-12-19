import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0092
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1266679808,1268776960]. -/
theorem ok :
    finalOK (runWide bank 604 ⟨1392718510998211361708,1392719505387325010993,23045393918773,23045399672455,p0092,true⟩)
      1395031080642760681817 1395032075787724743733 23047212794869 23047218552647 = true := by decide +kernel

end Psi094.Range32.Chunks.C0092
