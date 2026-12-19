import Joins.G44
import Direct300.Search

namespace Direct300.S4310
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15293555600 15296940969 50172531612 50184176622

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4310
