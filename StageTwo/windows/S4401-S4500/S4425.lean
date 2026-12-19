import Joins.G45
import Direct300.Search

namespace Direct300.S4425
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15682631344 15686012475 51511650456 51523294403

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4425
