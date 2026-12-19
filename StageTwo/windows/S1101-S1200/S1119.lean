import Joins.G12
import Direct300.Search

namespace Direct300.S1119
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4230760160 4234355453 13014284511 13025916481

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1119
