import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0325
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1755316224,1757413376]. -/
theorem ok :
    finalOK (runWide bank 837 ⟨1929993747053891354452,1929994920648130708353,23404108975091,23404115683142,p0325,true⟩)
      1932294915145113124903 1932296089530117586849 23405421823157 23405428535304 = true := by decide +kernel

end Psi094.Range32.Chunks.C0325
