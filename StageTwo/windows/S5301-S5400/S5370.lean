import Joins.G54
import Direct300.Search

namespace Direct300.S5370
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18863822133 18867174652 62515182642 62526826591

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5370
