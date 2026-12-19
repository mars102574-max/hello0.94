import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0235
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1566572544,1568669696]. -/
theorem ok :
    finalOK (runWide bank 747 ⟨1722464323550306560818,1722465426834909923414,23279029910977,23279036250388,p0235,true⟩)
      1724772296761239129029 1724773400843478910184 23280500828169 23280507171676 = true := by decide +kernel

end Psi094.Range32.Chunks.C0235
