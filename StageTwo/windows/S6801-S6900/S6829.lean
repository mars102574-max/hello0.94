import Joins.G69
import Direct300.Search

namespace Direct300.S6829
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23728616577 23731934219 79503704825 79515348776

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6829
