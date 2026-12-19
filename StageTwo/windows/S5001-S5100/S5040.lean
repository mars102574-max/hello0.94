import Joins.G51
import Direct300.Search

namespace Direct300.S5040
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17755965606 17759327448 58672679341 58684323290

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5040
