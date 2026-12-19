import Joins.G61
import Direct300.Search

namespace Direct300.S6048
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21130832961 21134168137 70409780339 70421424288

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6048
