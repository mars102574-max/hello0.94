import Joins.G57
import Direct300.Search

namespace Direct300.S5656
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19821550731 19824895660 65845352173 65856996123

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5656
