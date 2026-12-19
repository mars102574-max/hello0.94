import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0668
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2474639360,2476736512]. -/
theorem ok :
    finalOK (runWide bank 1180 ⟨2720893382779645574451,2720894846863571661661,23781730766151,23781738879130,p0668,true⟩)
      2723195856185402081927 2723197321182711629438 23782662158887 23782670275962 = true := by decide +kernel

end Psi094.Range32.Chunks.C0668
