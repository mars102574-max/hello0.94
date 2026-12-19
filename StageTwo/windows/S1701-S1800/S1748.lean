import Joins.G18
import Direct300.Search

namespace Direct300.S1748
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6469442848 6472968537 20338017457 20349662466

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1748
