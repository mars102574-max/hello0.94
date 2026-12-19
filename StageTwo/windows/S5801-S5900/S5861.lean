import Joins.G59
import Direct300.Search

namespace Direct300.S5861
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20506728445 20510068186 68232361800 68244005753

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5861
