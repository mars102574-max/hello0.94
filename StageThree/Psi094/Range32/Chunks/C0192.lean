import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0192
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1476395008,1478492160]. -/
theorem ok :
    finalOK (runWide bank 704 ⟨1623305785856615563358,1623306856097966412694,23213843439998,23213849603280,p0192,true⟩)
      1625619320359859255701 1625620391368258999007 23215404135597 23215410302975 = true := by decide +kernel

end Psi094.Range32.Chunks.C0192
