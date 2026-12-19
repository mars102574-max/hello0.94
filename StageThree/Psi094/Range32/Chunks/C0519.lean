import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0519
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2162163712,2164260864]. -/
theorem ok :
    finalOK (runWide bank 1031 ⟨2377321948760169723631,2377323281399338510355,23633313248125,23633320750800,p0519,true⟩)
      2379625563305621524960 2379626896794736940341 23634379180839 23634386687610 = true := by decide +kernel

end Psi094.Range32.Chunks.C0519
