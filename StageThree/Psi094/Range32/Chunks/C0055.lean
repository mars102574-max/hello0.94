import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0055
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1189085184,1191182336]. -/
theorem ok :
    finalOK (runWide bank 567 ⟨1307411091907916222864,1307412058445310160134,22975888482192,22975894084322,p0055,true⟩)
      1309714648150202785955 1309715615439127524637 22977825946206 22977831552432 = true := by decide +kernel

end Psi094.Range32.Chunks.C0055
