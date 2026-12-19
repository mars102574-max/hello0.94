import Joins.G70
import Direct300.Search

namespace Direct300.S6954
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24143159797 24146474834 80959198503 80970842449

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6954
