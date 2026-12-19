import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0198
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1488977920,1491075072]. -/
theorem ok :
    finalOK (runWide bank 710 ⟨1637153354887375885881,1637154429720671561578,23223174555572,23223180743430,p0198,true⟩)
      1639460863334406970152 1639461938933972763914 23224722071436 23224728263390 = true := by decide +kernel

end Psi094.Range32.Chunks.C0198
