import Joins.G45
import Direct300.Search

namespace Direct300.S4470
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15834749030 15838128654 52035628180 52047272129

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4470
