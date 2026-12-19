import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0064
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1207959552,1210056704]. -/
theorem ok :
    finalOK (runWide bank 576 ⟨1328157782956759214291,1328158756263361629869,22993203966350,22993209605344,p0064,true⟩)
      1330464717795473102769 1330465691854885460161 22995111183640 22995116826730 = true := by decide +kernel

end Psi094.Range32.Chunks.C0064
