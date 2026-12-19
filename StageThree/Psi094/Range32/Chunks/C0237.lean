import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0237
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1570766848,1572864000]. -/
theorem ok :
    finalOK (runWide bank 749 ⟨1727078698851655514321,1727079803706731176170,23281969780195,23281976127798,p0237,true⟩)
      1729378622428046298038 1729379728052407016372 23283436772307 23283443124006 = true := by decide +kernel

end Psi094.Range32.Chunks.C0237
