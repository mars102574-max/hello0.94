import Joins.G61
import Direct300.Search

namespace Direct300.S6008
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20997406196 21000742335 69944022365 69955666314

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6008
