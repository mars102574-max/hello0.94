import Joins.G01
import Direct300.Search

namespace Direct300.S0016
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 72836169 77345482 176965298 188660732

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0016
