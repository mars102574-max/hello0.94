import Joins.G55
import Direct300.Search

namespace Direct300.S5411
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19001253081 19004604485 62992584570 63004228519

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5411
