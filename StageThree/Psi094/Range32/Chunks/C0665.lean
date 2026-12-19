import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0665
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2468347904,2470445056]. -/
theorem ok :
    finalOK (runWide bank 1177 ⟨2713962705892052231477,2713964167165839343702,23778931844657,23778939945348,p0665,true⟩)
      2716270627350858634410 2716272089519142463018 23779865610377 23779873715164 = true := by decide +kernel

end Psi094.Range32.Chunks.C0665
