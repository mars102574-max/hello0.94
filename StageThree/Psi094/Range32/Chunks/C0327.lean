import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0327
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1759510528,1761607680]. -/
theorem ok :
    finalOK (runWide bank 839 ⟨1934604392724850201026,1934605567902054029568,23406733105505,23406739821748,p0327,true⟩)
      1936909634092815404816 1936910810066102176906 23408042825872 23408049546211 = true := by decide +kernel

end Psi094.Range32.Chunks.C0327
