import Joins.G52
import Direct300.Search

namespace Direct300.S5194
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18273348445 18276705856 60465847550 60477491499

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5194
