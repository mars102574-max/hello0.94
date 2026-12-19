import Joins.G03
import Direct300.Search

namespace Direct300.S0268
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1088012517 1091874287 3111686612 3123346880

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0268
