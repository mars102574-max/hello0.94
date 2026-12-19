import Joins.G71
import Direct300.Search

namespace Direct300.S7099
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24623626586 24626938667 82647571166 82659215116

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7099
