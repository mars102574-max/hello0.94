import Joins.G82
import Direct300.Search

namespace Direct300.S8182
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28199398154 28202690029 95257968372 95269612321

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8182
