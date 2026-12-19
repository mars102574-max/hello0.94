import Joins.G53
import Direct300.Search

namespace Direct300.S5240
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18427760153 18431116268 61001469221 61013113170

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5240
