import Joins.G45
import Direct300.Search

namespace Direct300.S4426
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15686012475 15689393573 51523294403 51534938354

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4426
