import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0751
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2648702976,2650800128]. -/
theorem ok :
    finalOK (runWide bank 1263 ⟨2912284778593694706161,2912286320140230858550,23856470331645,23856478784592,p0751,true⟩)
      2914593661817893403930 2914595204352584688369 23857340540492 23857348997535 = true := by decide +kernel

end Psi094.Range32.Chunks.C0751
