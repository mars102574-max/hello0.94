import Joins.G71
import Direct300.Search

namespace Direct300.S7100
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24626938667 24630250727 82659215116 82670859063

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7100
