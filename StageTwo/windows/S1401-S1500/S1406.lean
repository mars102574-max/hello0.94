import Joins.G15
import Direct300.Search

namespace Direct300.S1406
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5257796436 5261357700 16355424233 16367069240

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1406
