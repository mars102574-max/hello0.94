import Joins.G69
import Direct300.Search

namespace Direct300.S6814
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23678849432 23682167389 79329045586 79340689534

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6814
