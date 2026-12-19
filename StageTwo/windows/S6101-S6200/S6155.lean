import Joins.G62
import Direct300.Search

namespace Direct300.S6155
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21487561580 21490894213 71655682927 71667326877

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6155
