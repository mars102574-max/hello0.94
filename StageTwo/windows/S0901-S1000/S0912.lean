import Joins.G10
import Direct300.Search

namespace Direct300.S0912
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3483058237 3486688239 10606466801 10618098769

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0912
