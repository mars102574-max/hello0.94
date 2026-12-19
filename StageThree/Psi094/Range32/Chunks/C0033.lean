import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0033
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1142947840,1145044992]. -/
theorem ok :
    finalOK (runWide bank 545 ⟨1256678118391723699183,1256679068361181614760,22932376989450,22932382501468,p0033,true⟩)
      1258976272858649575577 1258977223577907957194 22934392591582 22934398107696 = true := by decide +kernel

end Psi094.Range32.Chunks.C0033
