import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0250
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1598029824,1600126976]. -/
theorem ok :
    finalOK (runWide bank 762 ⟨1757060841427660629691,1757061956336278940160,23300889684848,23300896085699,p0250,true⟩)
      1759364287204118654953 1759365402886817449914 23302331665882 23302338070829 = true := by decide +kernel

end Psi094.Range32.Chunks.C0250
