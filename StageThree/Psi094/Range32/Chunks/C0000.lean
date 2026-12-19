import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0000
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1073741824,1075838976]. -/
theorem ok :
    finalOK (runWide bank 512 ⟨1180600100642160971713,1180601025771048394560,22863700261868,22863705638718,p0000,true⟩)
      1182902594553227051626 1182903520434731852573 22865845649620 22865851030566 = true := by decide +kernel

end Psi094.Range32.Chunks.C0000
