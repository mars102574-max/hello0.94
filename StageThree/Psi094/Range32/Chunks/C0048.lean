import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0048
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1174405120,1176502272]. -/
theorem ok :
    finalOK (runWide bank 560 ⟨1291277776225971251501,1291278737500167311066,22962229790273,22962235363731,p0048,true⟩)
      1293585498501272368380 1293586460528299601177 22964191451043 22964197028597 = true := by decide +kernel

end Psi094.Range32.Chunks.C0048
