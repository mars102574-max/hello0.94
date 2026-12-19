import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0200
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1493172224,1495269376]. -/
theorem ok :
    finalOK (runWide bank 712 ⟨1641769384640369892020,1641770461006152597560,23226267412283,23226273608333,p0200,true⟩)
      1644079034939406489897 1644080112071933232935 23227810584225 23227816784371 = true := by decide +kernel

end Psi094.Range32.Chunks.C0200
