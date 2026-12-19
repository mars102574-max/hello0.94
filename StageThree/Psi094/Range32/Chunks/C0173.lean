import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0173
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1436549120,1438646272]. -/
theorem ok :
    finalOK (runWide bank 685 ⟨1579495828949613563416,1579496884696719849739,23183761378891,23183767464349,p0173,true⟩)
      1581795563603217502220 1581796620109692535935 23185365332429 23185371421983 = true := by decide +kernel

end Psi094.Range32.Chunks.C0173
