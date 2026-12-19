import Joins.G56
import Direct300.Search

namespace Direct300.S5572
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19540484099 19543831213 64867260423 64878904373

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5572
