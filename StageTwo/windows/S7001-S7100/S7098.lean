import Joins.G71
import Direct300.Search

namespace Direct300.S7098
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24620314485 24623626586 82635927217 82647571166

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7098
