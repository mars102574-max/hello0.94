import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0343
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1793064960,1795162112]. -/
theorem ok :
    finalOK (runWide bank 855 ⟨1971502242619945589965,1971503430506291982626,23427503689525,23427510471304,p0343,true⟩)
      1973809704202551858204 1973810892884679228623 23428788914761 23428795700636 = true := by decide +kernel

end Psi094.Range32.Chunks.C0343
