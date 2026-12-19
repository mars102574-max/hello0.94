import Joins.G71
import Direct300.Search

namespace Direct300.S7030
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24395044131 24398357611 81844138657 81855782607

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7030
