import Joins.G74
import Direct300.Search

namespace Direct300.S7387
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25576684358 25579990755 86001028594 86012672543

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7387
