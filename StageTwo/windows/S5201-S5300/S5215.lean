import Joins.G53
import Direct300.Search

namespace Direct300.S5215
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18343848143 18347204961 60710370486 60722014436

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5215
