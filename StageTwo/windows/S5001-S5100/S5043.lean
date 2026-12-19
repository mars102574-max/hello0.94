import Joins.G51
import Direct300.Search

namespace Direct300.S5043
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17766051044 17769412798 58707611189 58719255138

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5043
