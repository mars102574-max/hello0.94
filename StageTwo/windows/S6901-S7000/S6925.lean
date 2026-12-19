import Joins.G70
import Direct300.Search

namespace Direct300.S6925
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24047014712 24050330349 80621523969 80633167917

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6925
