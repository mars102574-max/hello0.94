import Joins.G27
import Direct300.Search

namespace Direct300.S2670
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9686780052 9690238485 31074716150 31086361159

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2670
