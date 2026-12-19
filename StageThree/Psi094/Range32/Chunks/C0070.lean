import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0070
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1220542464,1222639616]. -/
theorem ok :
    finalOK (runWide bank 582 ⟨1342000988664063635506,1342001966488455413232,23004597959309,23004603622879,p0070,true⟩)
      1344302679595304319940 1344303658172040790736 23006485531380 23006491199046 = true := by decide +kernel

end Psi094.Range32.Chunks.C0070
