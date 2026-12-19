import Joins.G93
import Direct300.Search

namespace Direct300.S9265
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31754822114 31758096495 107868365579 107880009527

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9265
