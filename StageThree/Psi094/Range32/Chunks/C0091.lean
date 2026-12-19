import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0091
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1264582656,1266679808]. -/
theorem ok :
    finalOK (runWide bank 603 ⟨1390410928694806501973,1390411922329791498444,23043572028793,23043577778379,p0091,true⟩)
      1392718510998211361708 1392719505387325010993 23045393918773 23045399672455 = true := by decide +kernel

end Psi094.Range32.Chunks.C0091
