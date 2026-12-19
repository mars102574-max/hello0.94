import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0347
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1801453568,1803550720]. -/
theorem ok :
    finalOK (runWide bank 859 ⟨1980734651071015104125,1980735842151147728683,23432635601103,23432642399266,p0347,true⟩)
      1983038747330287661322 1983039939212733539710 23433914845055 23433921647314 = true := by decide +kernel

end Psi094.Range32.Chunks.C0347
