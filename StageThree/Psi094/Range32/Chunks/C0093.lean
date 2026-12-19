import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0093
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1268776960,1270874112]. -/
theorem ok :
    finalOK (runWide bank 605 ⟨1395031080642760681817,1395032075787724743733,23047212794869,23047218552647,p0093,true⟩)
      1397339372758529814331 1397340368657945344229 23049028667037 23049034428911 = true := by decide +kernel

end Psi094.Range32.Chunks.C0093
