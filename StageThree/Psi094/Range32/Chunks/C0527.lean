import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0527
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2178940928,2181038080]. -/
theorem ok :
    finalOK (runWide bank 1039 ⟨2395776661930747988327,2395778001398328710718,23641811914570,23641819450013,p0527,true⟩)
      2398079319545817656153 2398080659874948921013 23642869643829 23642877183368 = true := by decide +kernel

end Psi094.Range32.Chunks.C0527
