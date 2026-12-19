import Joins.G29
import Direct300.Search

namespace Direct300.S2802
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10142797507 10146248438 32611857395 32623502405

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2802
