import Joins.G20
import Direct300.Search

namespace Direct300.S1946
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7165794119 7169302530 22643729323 22655374331

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1946
