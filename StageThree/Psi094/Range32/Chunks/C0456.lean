import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0456
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2030043136,2032140288]. -/
theorem ok :
    finalOK (runWide bank 968 ⟨2232055377071863339978,2232056656820537944323,23563986531716,23563993776343,p0456,true⟩)
      2234360838732186458421 2234362119309223450143 23565121802544 23565129051267 = true := by decide +kernel

end Psi094.Range32.Chunks.C0456
