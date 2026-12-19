import Joins.G21
import Direct300.Search

namespace Direct300.S2089
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7666682308 7670179392 24308965671 24320610680

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2089
