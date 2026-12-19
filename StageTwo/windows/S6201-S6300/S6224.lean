import Joins.G63
import Direct300.Search

namespace Direct300.S6224
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21717458239 21720789257 72459115437 72470759386

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6224
