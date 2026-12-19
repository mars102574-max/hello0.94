import Joins.G52
import Direct300.Search

namespace Direct300.S5196
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18280063239 18283420593 60489135448 60500779396

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5196
