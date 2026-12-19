import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0592
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2315255808,2317352960]. -/
theorem ok :
    finalOK (runWide bank 1104 ⟨2545671209826677950000,2545672605639182657553,23708531502847,23708539304530,p0592,true⟩)
      2547977185484586215210 2547978582190401410862 23709526984386 23709534790165 = true := by decide +kernel

end Psi094.Range32.Chunks.C0592
