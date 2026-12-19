import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0903
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2967470080,2969567232]. -/
theorem ok :
    finalOK (runWide bank 1415 ⟨3262774663947724881410,3262776357093183235130,23981418146221,23981427221760,p0903,true⟩)
      3265081102153019195103 3265082796297569515200 23982194909506 23982203989141 = true := by decide +kernel

end Psi094.Range32.Chunks.C0903
