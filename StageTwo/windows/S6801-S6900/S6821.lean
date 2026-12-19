import Joins.G69
import Direct300.Search

namespace Direct300.S6821
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23702074690 23705392499 79410553232 79422197179

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6821
