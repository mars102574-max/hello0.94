import Joins.G85
import Direct300.Search

namespace Direct300.S8468
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29140178496 29143465518 98588137902 98599781853

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8468
