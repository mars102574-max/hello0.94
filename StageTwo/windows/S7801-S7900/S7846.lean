import Joins.G79
import Direct300.Search

namespace Direct300.S7846
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27092334416 27095632234 91345601371 91357245322

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7846
