import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0749
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2644508672,2646605824]. -/
theorem ok :
    finalOK (runWide bank 1261 ⟨2907674731972082624080,2907676271547595918284,23854727845031,23854736289786,p0749,true⟩)
      2909980977543100959785 2909982518133255099468 23855599433523 23855607882374 = true := by decide +kernel

end Psi094.Range32.Chunks.C0749
