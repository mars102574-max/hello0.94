import Joins.G64
import Direct300.Search

namespace Direct300.S6358
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22163609002 22166936940 74019404655 74031048607

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6358
