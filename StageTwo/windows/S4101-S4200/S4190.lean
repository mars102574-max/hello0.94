import Joins.G42
import Direct300.Search

namespace Direct300.S4190
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14887057005 14890446599 48775130479 48786775491

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4190
