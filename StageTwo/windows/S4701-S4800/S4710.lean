import Joins.G48
import Direct300.Search

namespace Direct300.S4710
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 16644921261 16648293114 54830176036 54841819986

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4710
