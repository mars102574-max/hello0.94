import Joins.G45
import Direct300.Search

namespace Direct300.S4420
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15665725181 15669106481 51453430707 51465074656

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4420
