import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0344
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1795162112,1797259264]. -/
theorem ok :
    finalOK (runWide bank 856 ⟨1973809704202551858204,1973810892884679228623,23428788914761,23428795700636,p0344,true⟩)
      1976121310431619571372 1976122499913243657745 23430072639435 23430079429406 = true := by decide +kernel

end Psi094.Range32.Chunks.C0344
