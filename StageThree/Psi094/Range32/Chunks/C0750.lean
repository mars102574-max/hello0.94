import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0750
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2646605824,2648702976]. -/
theorem ok :
    finalOK (runWide bank 1262 ⟨2909980977543100959785,2909982518133255099468,23855599433523,23855607882374,p0750,true⟩)
      2912284778593694706161 2912286320140230858550 23856470331645 23856478784592 = true := by decide +kernel

end Psi094.Range32.Chunks.C0750
