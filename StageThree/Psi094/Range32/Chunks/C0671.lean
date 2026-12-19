import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0671
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2480930816,2483027968]. -/
theorem ok :
    finalOK (runWide bank 1183 ⟨2727811645036035012454,2727813111885895385116,23784522580721,23784530705988,p0671,true⟩)
      2730117504300457401865 2730118972066461551931 23785451612503 23785459741866 = true := by decide +kernel

end Psi094.Range32.Chunks.C0671
