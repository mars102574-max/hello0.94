import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0477
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2074083328,2076180480]. -/
theorem ok :
    finalOK (runWide bank 989 ⟨2280472945219388160084,2280474242441233253455,23587584476950,23587591807593,p0477,true⟩)
      2282780808798057304827 2282782106856242246836 23588695654037 23588702988776 = true := by decide +kernel

end Psi094.Range32.Chunks.C0477
