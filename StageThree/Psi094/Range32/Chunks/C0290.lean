import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0290
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1681915904,1684013056]. -/
theorem ok :
    finalOK (runWide bank 802 ⟨1849283092866965062836,1849284238910437322288,23357142888856,23357149453547,p0290,true⟩)
      1851590752902847906384 1851591899729479818188 23358512995254 23358519564041 = true := by decide +kernel

end Psi094.Range32.Chunks.C0290
