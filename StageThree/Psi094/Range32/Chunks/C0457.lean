import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0457
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2032140288,2034237440]. -/
theorem ok :
    finalOK (runWide bank 969 ⟨2234360838732186458421,2234362119309223450143,23565121802544,23565129051267,p0457,true⟩)
      2236672715274949367078 2236673996677443752293 23566255902386 23566263155205 = true := by decide +kernel

end Psi094.Range32.Chunks.C0457
