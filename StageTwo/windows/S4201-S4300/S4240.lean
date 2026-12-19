import Joins.G43
import Direct300.Search

namespace Direct300.S4240
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15056493084 15059880902 49357380951 49369025961

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4240
