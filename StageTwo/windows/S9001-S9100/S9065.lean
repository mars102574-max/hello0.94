import Joins.G91
import Direct300.Search

namespace Direct300.S9065
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31099639710 31102917150 105539575697 105551219648

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9065
