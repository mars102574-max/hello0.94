import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0071
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1222639616,1224736768]. -/
theorem ok :
    finalOK (runWide bank 583 ⟨1344302679595304319940,1344303658172040790736,23006485531380,23006491199046,p0071,true⟩)
      1346609392772807888170 1346610372102484060800 23008369868527 23008375540289 = true := by decide +kernel

end Psi094.Range32.Chunks.C0071
