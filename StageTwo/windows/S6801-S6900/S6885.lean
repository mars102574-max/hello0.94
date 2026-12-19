import Joins.G69
import Direct300.Search

namespace Direct300.S6885
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23914372194 23917688662 80155765994 80167409940

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6885
