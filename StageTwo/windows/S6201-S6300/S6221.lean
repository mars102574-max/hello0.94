import Joins.G63
import Direct300.Search

namespace Direct300.S6221
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21707465044 21710796132 72424183586 72435827535

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6221
