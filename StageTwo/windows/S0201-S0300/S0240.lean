import Joins.G03
import Direct300.Search

namespace Direct300.S0240
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 979578058 983461274 2785199157 2796859423

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0240
