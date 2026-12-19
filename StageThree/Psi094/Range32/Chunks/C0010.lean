import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0010
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1094713344,1096810496]. -/
theorem ok :
    finalOK (runWide bank 522 ⟨1203665344067105254250,1203666276732496179996,22884968058747,22884973476557,p0010,true⟩)
      1205972182443886904969 1205973115862707098486 22887072386244 22887077808150 = true := by decide +kernel

end Psi094.Range32.Chunks.C0010
