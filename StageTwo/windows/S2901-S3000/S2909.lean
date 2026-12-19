import Joins.G30
import Direct300.Search

namespace Direct300.S2909
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10511737374 10515182500 33857873403 33869518411

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2909
