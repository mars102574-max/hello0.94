import Joins.G70
import Direct300.Search

namespace Direct300.S6926
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24050330349 24053645966 80633167917 80644811868

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6926
