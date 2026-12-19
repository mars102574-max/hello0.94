import Joins.G93
import Direct300.Search

namespace Direct300.S9206
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31561606803 31564882079 107181372565 107193016515

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9206
