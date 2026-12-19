import Joins.G82
import Direct300.Search

namespace Direct300.S8163
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28136849241 28140141445 95036733333 95048377282

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8163
