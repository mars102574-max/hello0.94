import Joins.G91
import Direct300.Search

namespace Direct300.S9043
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31027532126 31030809906 105283408810 105295052759

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9043
