import Joins.G21
import Direct300.Search

namespace Direct300.S2050
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7530236147 7533736235 23854810304 23866455313

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2050
