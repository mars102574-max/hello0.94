import Joins.G83
import Direct300.Search

namespace Direct300.S8300
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28587720670 28591010521 96631954401 96643598353

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8300
