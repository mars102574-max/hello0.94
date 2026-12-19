import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0308
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1719664640,1721761792]. -/
theorem ok :
    finalOK (runWide bank 820 ⟨1890800769944513420016,1890801930123544708537,23381547323320,23381553961739,p0308,true⟩)
      1893106841005185245335 1893108001970942704134 23382887372455 23382894014970 = true := by decide +kernel

end Psi094.Range32.Chunks.C0308
