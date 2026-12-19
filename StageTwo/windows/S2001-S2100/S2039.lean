import Joins.G21
import Direct300.Search

namespace Direct300.S2039
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7491730036 7495230982 23726715201 23738360209

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2039
