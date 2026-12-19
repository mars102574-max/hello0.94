import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0126
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1337982976,1340080128]. -/
theorem ok :
    finalOK (runWide bank 638 ⟨1471128858415260427316,1471129878486967080585,23105607592970,23105613485916,p0126,true⟩)
      1473425733668189287375 1473426754493235094935 23107329613961 23107335511003 = true := by decide +kernel

end Psi094.Range32.Chunks.C0126
