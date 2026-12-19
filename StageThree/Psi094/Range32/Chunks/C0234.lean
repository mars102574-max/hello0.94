import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0234
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1564475392,1566572544]. -/
theorem ok :
    finalOK (runWide bank 746 ⟨1720163846182130473963,1720164948697286466024,23277557023368,23277563358683,p0234,true⟩)
      1722464323550306560818 1722465426834909923414 23279029910977 23279036250388 = true := by decide +kernel

end Psi094.Range32.Chunks.C0234
