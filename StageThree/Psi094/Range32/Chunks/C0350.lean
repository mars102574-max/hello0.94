import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0350
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1807745024,1809842176]. -/
theorem ok :
    finalOK (runWide bank 862 ⟨1987649848721460345473,1987651042199174556194,23436468876509,23436475686960,p0350,true⟩)
      1989956235715738374261 1989957429988526725181 23437743670903 23437750485450 = true := by decide +kernel

end Psi094.Range32.Chunks.C0350
