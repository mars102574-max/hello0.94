import Joins.G67
import Direct300.Search

namespace Direct300.S6660
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23167630309 23170951554 77535877376 77547521326

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6660
