import Joins.G30
import Direct300.Search

namespace Direct300.S2986
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10776858044 10780299136 34754539127 34766184138

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2986
