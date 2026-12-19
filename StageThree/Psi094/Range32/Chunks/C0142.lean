import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0142
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1371537408,1373634560]. -/
theorem ok :
    finalOK (runWide bank 654 ⟨1508028992271759817299,1508030024457353192741,23132841434608,23132847393090,p0142,true⟩)
      1510332320301779068000 1510333353244487702442 23134521358700 23134527321278 = true := by decide +kernel

end Psi094.Range32.Chunks.C0142
