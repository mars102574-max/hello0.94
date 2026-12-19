import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0351
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1809842176,1811939328]. -/
theorem ok :
    finalOK (runWide bank 863 ⟨1989956235715738374261,1989957429988526725181,23437743670903,23437750485450,p0351,true⟩)
      1992258833813960131144 1992260028880759050096 23439016988988 23439023807631 = true := by decide +kernel

end Psi094.Range32.Chunks.C0351
