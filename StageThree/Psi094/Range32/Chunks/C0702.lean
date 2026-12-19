import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0702
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2545942528,2548039680]. -/
theorem ok :
    finalOK (runWide bank 1214 ⟨2799295775331257938799,2799297270792831157486,23812963698581,23812971950824,p0702,true⟩)
      2801600390082609475259 2801601886475286227819 23813869016842 23813877273181 = true := by decide +kernel

end Psi094.Range32.Chunks.C0702
