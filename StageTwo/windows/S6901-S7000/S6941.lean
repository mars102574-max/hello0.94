import Joins.G70
import Direct300.Search

namespace Direct300.S6941
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24100062426 24103377732 80807827161 80819471110

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6941
