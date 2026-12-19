import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0264
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1627389952,1629487104]. -/
theorem ok :
    finalOK (runWide bank 776 ⟨1789332903348299720049,1789334029112916641695,23320907331408,23320913789603,p0264,true⟩)
      1791641579902216797941 1791642706446380683427 23322323314000 23322329776291 = true := by decide +kernel

end Psi094.Range32.Chunks.C0264
