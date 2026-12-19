import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0793
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2736783360,2738880512]. -/
theorem ok :
    finalOK (runWide bank 1305 ⟨3009123255134176180920,3009124837417672870155,23892438778728,23892447403707,p0793,true⟩)
      3011431038553253072985 3011432621789251436994 23893280991484 23893289620559 = true := by decide +kernel

end Psi094.Range32.Chunks.C0793
