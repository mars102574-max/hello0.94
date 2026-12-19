import Joins.G27
import Direct300.Search

namespace Direct300.S2625
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9531089785 9534550869 30550690724 30562335735

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2625
