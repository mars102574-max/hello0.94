import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0152
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1392508928,1394606080]. -/
theorem ok :
    finalOK (runWide bank 664 ⟨1531081574782339919264,1531082614567497685084,23149526277994,23149532277436,p0152,true⟩)
      1533382970733137996154 1533384011275858544223 23151180920978 23151186924516 = true := by decide +kernel

end Psi094.Range32.Chunks.C0152
