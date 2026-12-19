import Joins.G92
import Direct300.Search

namespace Direct300.S9140
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31345404856 31348681140 106412871903 106424515852

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9140
