import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0291
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1684013056,1686110208]. -/
theorem ok :
    finalOK (runWide bank 803 ⟨1851590752902847906384,1851591899729479818188,23358512995254,23358519564041,p0291,true⟩)
      1853893222129549395511 1853894369740042550081 23359881396476 23359887969359 = true := by decide +kernel

end Psi094.Range32.Chunks.C0291
