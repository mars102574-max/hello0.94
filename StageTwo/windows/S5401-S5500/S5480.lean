import Joins.G55
import Direct300.Search

namespace Direct300.S5480
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19232436736 19235786285 63796017077 63807661028

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5480
