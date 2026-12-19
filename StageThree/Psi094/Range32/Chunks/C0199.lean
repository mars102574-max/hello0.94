import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0199
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1491075072,1493172224]. -/
theorem ok :
    finalOK (runWide bank 711 ⟨1639460863334406970152,1639461938933972763914,23224722071436,23224728263390,p0199,true⟩)
      1641769384640369892020 1641770461006152597560 23226267412283 23226273608333 = true := by decide +kernel

end Psi094.Range32.Chunks.C0199
