import Joins.G24
import Direct300.Search

namespace Direct300.S2341
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8545636123 8549115164 27243508048 27255153058

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2341
