import Joins.G42
import Direct300.Search

namespace Direct300.S4166
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14805696009 14809086463 48495650255 48507295263

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4166
