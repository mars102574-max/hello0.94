import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0013
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1101004800,1103101952]. -/
theorem ok :
    finalOK (runWide bank 525 ⟨1210584693614811326554,1210585628539960043045,22891268997344,22891274427442,p0013,true⟩)
      1212890232174766265195 1212891167852764939284 22893361311521 22893366745715 = true := by decide +kernel

end Psi094.Range32.Chunks.C0013
