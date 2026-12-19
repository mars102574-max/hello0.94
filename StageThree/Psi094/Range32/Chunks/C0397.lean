import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0397
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1906311168,1908408320]. -/
theorem ok :
    finalOK (runWide bank 909 ⟨2096008150550843426505,2096009381801012855681,23494841666650,23494848669613,p0397,true⟩)
      2098311279947639287079 2098312512003560484829 23496050583636 23496057590695 = true := by decide +kernel

end Psi094.Range32.Chunks.C0397
