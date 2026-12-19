import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0132
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1350565888,1352663040]. -/
theorem ok :
    finalOK (runWide bank 644 ⟨1484960615216212190076,1484961639825678258319,23115899494971,23115905412493,p0132,true⟩)
      1487264037758315243539 1487265063123745046889 23117605484682 23117611406300 = true := by decide +kernel

end Psi094.Range32.Chunks.C0132
