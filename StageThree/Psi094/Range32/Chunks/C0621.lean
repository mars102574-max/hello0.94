import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0621
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (2376073216,2378170368]. -/
theorem ok :
    finalOK (runWide bank 1133 ⟨2612519378974411382654,2612520800454135895578,23737040715631,23737048636098,p0621,true⟩)
      2614826061096212376541 2614827483484579855200 23738010728220 23738018652783 = true := by decide +kernel

end Psi094.Range32.Chunks.C0621
