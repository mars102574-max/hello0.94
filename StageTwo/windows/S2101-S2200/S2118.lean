import Joins.G22
import Direct300.Search

namespace Direct300.S2118
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7768066962 7771561853 24646670944 24658315956

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2118
