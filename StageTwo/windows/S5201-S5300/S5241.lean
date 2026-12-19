import Joins.G53
import Direct300.Search

namespace Direct300.S5241
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18431116268 18434472355 61013113170 61024757118

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5241
