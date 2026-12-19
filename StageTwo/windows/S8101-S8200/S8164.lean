import Joins.G82
import Direct300.Search

namespace Direct300.S8164
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28140141445 28143433632 95048377282 95060021235

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8164
