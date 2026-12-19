import Joins.G93
import Direct300.Search

namespace Direct300.S9248
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31699155316 31702429955 107670418438 107682062389

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9248
