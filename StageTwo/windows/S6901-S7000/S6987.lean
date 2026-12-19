import Joins.G70
import Direct300.Search

namespace Direct300.S6987
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24252545177 24255859536 81343448832 81355092781

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6987
