import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0053
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1184890880,1186988032]. -/
theorem ok :
    finalOK (runWide bank 565 ⟨1302798152925998332983,1302799117958460516283,22972003281869,22972008875807,p0053,true⟩)
      1305100734193298271370 1305101699976953858292 22973947598118 22973953196152 = true := by decide +kernel

end Psi094.Range32.Chunks.C0053
