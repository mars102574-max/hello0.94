import Joins.G70
import Direct300.Search

namespace Direct300.S6986
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24249230797 24252545177 81331804881 81343448832

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6986
