import Joins.G01
import Direct300.Search

namespace Direct300.S0040
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 177951017 182230574 457655726 469351159

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0040
