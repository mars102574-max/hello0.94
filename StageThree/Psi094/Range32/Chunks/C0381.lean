import Psi094.Range32.Bank
import Psi094.Range32.Result

namespace Psi094.Range32.Chunks.C0381
open Psi094.Range32.Data
set_option maxHeartbeats 0
set_option maxRecDepth 262144

/-- Exact kernel check on (1872756736,1874853888]. -/
theorem ok :
    finalOK (runWide bank 893 ⟨2059107450273502463251,2059108668591712715147,23475316005155,23475322942582,p0381,true⟩)
      2061416777540038374020 2061417996664928370896 23476546570411 23476553511934 = true := by decide +kernel

end Psi094.Range32.Chunks.C0381
