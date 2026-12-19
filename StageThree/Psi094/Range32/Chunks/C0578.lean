import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0578
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2285895680,2287992832]. -/
theorem ok :
    finalOK (runWide bank 1090 ⟨2513377138270851389673,2513378521837563383541,23694499288408,23694507032747,p0578,true⟩)
      2515687081122687131695 2515688465552786056687 23695507550126 23695515298561 = true := by decide +kernel

end Psi094.Range32.Chunks.C0578
