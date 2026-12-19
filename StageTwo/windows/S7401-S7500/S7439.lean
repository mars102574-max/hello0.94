import Joins.G75
import Direct300.Search

namespace Direct300.S7439
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25748591455 25751896851 86606513965 86618157912

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7439
