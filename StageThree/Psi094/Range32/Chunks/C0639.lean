import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0639
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2413821952,2415919104]. -/
theorem ok :
    finalOK (runWide bank 1151 ⟨2654012375847840276760,2654013813525984738024,23754371341626,23754379335821,p0639,true⟩)
      2656315562711217618645 2656317001272179700252 23755326191140 23755334189431 = true := by decide +kernel

end Psi094.Range32.Chunks.C0639
