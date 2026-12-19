import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0476
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2071986176,2074083328]. -/
theorem ok :
    finalOK (runWide bank 988 ⟨2278163334041749984275,2278164630420545672501,23586472175752,23586479502299,p0476,true⟩)
      2280472945219388160084 2280474242441233253455 23587584476950 23587591807593 = true := by decide +kernel

end Psi094.Range32.Chunks.C0476
