import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0193
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1478492160,1480589312]. -/
theorem ok :
    finalOK (runWide bank 705 ⟨1625619320359859255701,1625620391368258999007,23215404135597,23215410302975,p0193,true⟩)
      1627923213112297392047 1627924284884701272414 23216962619002 23216968790476 = true := by decide +kernel

end Psi094.Range32.Chunks.C0193
