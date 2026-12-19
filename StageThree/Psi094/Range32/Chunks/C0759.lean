import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0759
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2665480192,2667577344]. -/
theorem ok :
    finalOK (runWide bank 1271 ⟨2930731491699554342016,2930733041050840126763,23863412793910,23863421279625,p0759,true⟩)
      2933035605548985943522 2933037155892002313852 23864277527575 23864286017386 = true := by decide +kernel

end Psi094.Range32.Chunks.C0759
