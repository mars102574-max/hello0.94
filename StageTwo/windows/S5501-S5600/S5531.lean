import Joins.G56
import Direct300.Search

namespace Direct300.S5531
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19403229785 19406577978 64389858497 64401502445

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5531
