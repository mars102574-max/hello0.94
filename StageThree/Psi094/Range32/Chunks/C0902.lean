import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0902
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2965372928,2967470080]. -/
theorem ok :
    finalOK (runWide bank 1414 ⟨3260465926400924638583,3260467618546894477367,23980640833794,23980649905237,p0902,true⟩)
      3262774663947724881410 3262776357093183235130 23981418146221 23981427221760 = true := by decide +kernel

end Psi094.Range32.Chunks.C0902
