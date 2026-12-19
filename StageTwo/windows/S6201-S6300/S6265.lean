import Joins.G63
import Direct300.Search

namespace Direct300.S6265
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21854010958 21857341026 72936517362 72948161312

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6265
