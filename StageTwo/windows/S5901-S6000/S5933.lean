import Joins.G60
import Direct300.Search

namespace Direct300.S5933
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20747126552 20750464516 69070726160 69082370109

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5933
