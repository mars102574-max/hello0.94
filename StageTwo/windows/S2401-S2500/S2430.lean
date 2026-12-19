import Joins.G25
import Direct300.Search

namespace Direct300.S2430
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8855010625 8858483794 28279913885 28291558894

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2430
