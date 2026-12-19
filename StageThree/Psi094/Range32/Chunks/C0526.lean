import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0526
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2176843776,2178940928]. -/
theorem ok :
    finalOK (runWide bank 1038 ⟨2393467121352549316907,2393468459965371476596,23640753166790,23640760698137,p0526,true⟩)
      2395776661930747988327 2395778001398328710718 23641811914570 23641819450013 = true := by decide +kernel

end Psi094.Range32.Chunks.C0526
