import Joins.G78
import Direct300.Search

namespace Direct300.S7792
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26914225338 26917524136 90716828103 90728472052

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7792
