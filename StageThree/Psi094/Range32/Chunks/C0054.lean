import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0054
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1186988032,1189085184]. -/
theorem ok :
    finalOK (runWide bank 566 ⟨1305100734193298271370,1305101699976953858292,22973947598118,22973953196152,p0054,true⟩)
      1307411091907916222864 1307412058445310160134 22975888482192 22975894084322 = true := by decide +kernel

end Psi094.Range32.Chunks.C0054
