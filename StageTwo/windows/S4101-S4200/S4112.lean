import Joins.G42
import Direct300.Search

namespace Direct300.S4112
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14622557798 14625950209 47866819745 47878464755

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4112
