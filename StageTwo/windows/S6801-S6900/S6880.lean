import Joins.G69
import Direct300.Search

namespace Direct300.S6880
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23897789538 23901106111 80097546247 80109190196

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6880
