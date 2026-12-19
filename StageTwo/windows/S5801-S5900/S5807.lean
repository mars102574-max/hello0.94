import Joins.G59
import Direct300.Search

namespace Direct300.S5807
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20326345488 20329686576 67603588532 67615232484

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5807
