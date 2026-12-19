import Joins.G83
import Direct300.Search

namespace Direct300.S8259
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28452822111 28456112661 96154552477 96166196425

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8259
