import Joins.G84
import Direct300.Search

namespace Direct300.S8314
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28633777031 28637066643 96794969695 96806613643

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8314
