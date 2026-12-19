import Joins.G78
import Direct300.Search

namespace Direct300.S7726
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26696464230 26699764237 89948327444 89959971394

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7726
