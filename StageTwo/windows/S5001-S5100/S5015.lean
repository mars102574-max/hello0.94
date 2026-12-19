import Joins.G51
import Direct300.Search

namespace Direct300.S5015
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17671910037 17675272612 58381580605 58393224554

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5015
