import Joins.G94
import Direct300.Search

namespace Direct300.S9355
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 32049456134 32052729163 108916321023 108927964975

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9355
