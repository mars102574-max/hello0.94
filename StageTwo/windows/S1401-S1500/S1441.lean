import Joins.G15
import Direct300.Search

namespace Direct300.S1441
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5382371490 5385928702 16762999563 16774644573

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1441
