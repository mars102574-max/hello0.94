import Joins.G71
import Direct300.Search

namespace Direct300.S7028
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24388417110 24391730631 81820850757 81832494708

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7028
