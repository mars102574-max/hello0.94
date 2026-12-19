import Joins.G94
import Direct300.Search

namespace Direct300.S9389
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 32160730729 32164003250 109312215306 109323859254

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9389
