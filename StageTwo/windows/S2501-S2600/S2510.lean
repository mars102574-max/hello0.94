import Joins.G26
import Direct300.Search

namespace Direct300.S2510
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9132662229 9136130317 29211514639 29223159651

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2510
