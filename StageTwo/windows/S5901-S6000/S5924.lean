import Joins.G60
import Direct300.Search

namespace Direct300.S5924
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20717083769 20720421954 68965930612 68977574562

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5924
