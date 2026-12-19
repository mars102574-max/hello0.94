import Joins.G65
import Direct300.Search

namespace Direct300.S6464
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22516244621 22519570170 75253663294 75265307242

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6464
