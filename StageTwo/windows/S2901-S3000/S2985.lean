import Joins.G30
import Direct300.Search

namespace Direct300.S2985
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10773416901 10776858044 34742894117 34754539127

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2985
