import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0239
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1574961152,1577058304]. -/
theorem ok :
    finalOK (runWide bank 751 ⟨1731687243950259950417,1731688350348152073544,23284901809729,23284908165524,p0239,true⟩)
      1733996503527743084295 1733997610698941468020 23286364897672 23286371257563 = true := by decide +kernel

end Psi094.Range32.Chunks.C0239
