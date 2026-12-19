import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0730
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2604662784,2606759936]. -/
theorem ok :
    finalOK (runWide bank 1242 ⟨2863883409468685407649,2863884931029648364765,23838035020834,23838043387765,p0730,true⟩)
      2866186611581483834471 2866188134087727049258 23838919937485 23838928308512 = true := by decide +kernel

end Psi094.Range32.Chunks.C0730
