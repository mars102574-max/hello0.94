import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0431
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1977614336,1979711488]. -/
theorem ok :
    finalOK (runWide bank 943 ⟨2174402017131839168191,2174403276189640219063,23535216974579,23535224116806,p0431,true⟩)
      2176707631082381684457 2176708890960520288330 23536382326866 23536389473189 = true := by decide +kernel

end Psi094.Range32.Chunks.C0431
