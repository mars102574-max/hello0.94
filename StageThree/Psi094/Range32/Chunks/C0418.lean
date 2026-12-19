import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0418
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1950351360,1952448512]. -/
theorem ok :
    finalOK (runWide bank 930 ⟨2144419603445761008818,2144420851782560826380,23519953913215,23519961002194,p0418,true⟩)
      2146729509007256476155 2146730758161843138597 23521135546671 23521142639746 = true := by decide +kernel

end Psi094.Range32.Chunks.C0418
