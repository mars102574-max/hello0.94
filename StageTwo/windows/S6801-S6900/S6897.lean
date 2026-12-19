import Joins.G69
import Direct300.Search

namespace Direct300.S6897
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23954168442 23957484661 80295493384 80307137335

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6897
