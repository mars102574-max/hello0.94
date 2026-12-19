import Joins.G10
import Direct300.Search

namespace Direct300.S0918
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3504835441 3508464321 10676258617 10687890587

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0918
