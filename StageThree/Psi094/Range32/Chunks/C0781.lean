import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0781
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2711617536,2713714688]. -/
theorem ok :
    finalOK (runWide bank 1293 ⟨2981473652721872459880,2981475223345046258612,23882281582117,23882290157944,p0781,true⟩)
      2983777915925974597828 2983779487490018736138 23883131608236 23883140188159 = true := by decide +kernel

end Psi094.Range32.Chunks.C0781
