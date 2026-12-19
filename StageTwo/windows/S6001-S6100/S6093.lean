import Joins.G61
import Direct300.Search

namespace Direct300.S6093
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21280892191 21284226292 70933758063 70945402015

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6093
