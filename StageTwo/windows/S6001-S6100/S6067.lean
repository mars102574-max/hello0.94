import Joins.G61
import Direct300.Search

namespace Direct300.S6067
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21194197208 21197531928 70631015380 70642659327

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6067
