import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0752
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2650800128,2652897280]. -/
theorem ok :
    finalOK (runWide bank 1264 ⟨2914593661817893403930,2914595204352584688369,23857340540492,23857348997535,p0752,true⟩)
      2916892310706112110526 2916893854196270547603 23858210061154 23858218522293 = true := by decide +kernel

end Psi094.Range32.Chunks.C0752
