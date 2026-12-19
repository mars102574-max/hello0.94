import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0416
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1946157056,1948254208]. -/
theorem ok :
    finalOK (runWide bank 928 ⟨2139802026237114261186,2139803272935472358266,23517586829789,23517593910576,p0416,true⟩)
      2142112898843319578772 2142114146367110928989 23518771008501 23518778093384 = true := by decide +kernel

end Psi094.Range32.Chunks.C0416
