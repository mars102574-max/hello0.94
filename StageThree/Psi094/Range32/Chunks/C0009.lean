import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0009
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1092616192,1094713344]. -/
theorem ok :
    finalOK (runWide bank 521 ⟨1201358268235565425796,1201359200147393278747,22882859696091,22882865109805,p0009,true⟩)
      1203665344067105254250 1203666276732496179996 22884968058747 22884973476557 = true := by decide +kernel

end Psi094.Range32.Chunks.C0009
