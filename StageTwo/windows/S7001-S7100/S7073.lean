import Joins.G71
import Direct300.Search

namespace Direct300.S7073
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24537505396 24540818002 82344828482 82356472431

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7073
