import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0403
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1918894080,1920991232]. -/
theorem ok :
    finalOK (runWide bank 915 ⟨2109834152296755280099,2109835388415819049738,23502075310390,23502082337929,p0403,true⟩)
      2112135651745297370630 2112136888667584476505 23503276304345 23503283335980 = true := by decide +kernel

end Psi094.Range32.Chunks.C0403
