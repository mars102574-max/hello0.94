import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0098
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1279262720,1281359872]. -/
theorem ok :
    finalOK (runWide bank 610 ⟨1406561942342787081979,1406562941257235493515,23056262313744,23056268092002,p0098,true⟩)
      1408866932157489777215 1408867931825625974529 23058063313851 23058069096205 = true := by decide +kernel

end Psi094.Range32.Chunks.C0098
