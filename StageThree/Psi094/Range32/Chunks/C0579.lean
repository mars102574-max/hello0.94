import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0579
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2287992832,2290089984]. -/
theorem ok :
    finalOK (runWide bank 1091 ⟨2515687081122687131695,2515688465552786056687,23695507550126,23695515298561,p0579,true⟩)
      2517995901905775729514 2517997287211490660055 23696514888104 23696522640635 = true := by decide +kernel

end Psi094.Range32.Chunks.C0579
