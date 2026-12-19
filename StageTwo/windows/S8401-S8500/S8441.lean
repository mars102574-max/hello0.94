import Joins.G85
import Direct300.Search

namespace Direct300.S8441
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29051422607 29054710080 98273751266 98285395219

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8441
