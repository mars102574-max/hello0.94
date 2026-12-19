import Joins.G12
import Direct300.Search

namespace Direct300.S1130
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4270300150 4273893799 13142236178 13153868147

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1130
