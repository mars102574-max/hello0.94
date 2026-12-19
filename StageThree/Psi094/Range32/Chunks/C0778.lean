import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0778
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2705326080,2707423232]. -/
theorem ok :
    finalOK (runWide bank 1290 ⟨2974551743552473624284,2974553311253085312865,23879727553705,23879736117244,p0778,true⟩)
      2976859879737661453481 2976861448412150253079 23880579555868 23880588123503 = true := by decide +kernel

end Psi094.Range32.Chunks.C0778
