import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0856
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2868903936,2871001088]. -/
theorem ok :
    finalOK (runWide bank 1368 ⟨3154404510836107647175,3154406155602402610514,23944277067481,23944285950508,p0856,true⟩)
      3156710969974038985265 3156712615716391914009 23945080508158 23945089395281 = true := by decide +kernel

end Psi094.Range32.Chunks.C0856
