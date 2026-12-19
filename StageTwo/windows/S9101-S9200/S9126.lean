import Joins.G92
import Direct300.Search

namespace Direct300.S9126
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31299535267 31302811766 106249856611 106261500561

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9126
