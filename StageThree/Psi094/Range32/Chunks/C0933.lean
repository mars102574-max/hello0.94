import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0933
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (3030384640,3032481792]. -/
theorem ok :
    finalOK (runWide bank 1445 ⟨3331918453129883320826,3331920177618236418475,24004485600868,24004494799287,p0933,true⟩)
      3334230769733350702575 3334232495414761203609 24005246243103 24005255445618 = true := by decide +kernel

end Psi094.Range32.Chunks.C0933
