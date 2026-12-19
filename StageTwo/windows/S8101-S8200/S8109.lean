import Joins.G82
import Direct300.Search

namespace Direct300.S8109
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27959044427 27962337570 94407960066 94419604015

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8109
