import Joins.G89
import Direct300.Search

namespace Direct300.S8842
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30368380815 30371661751 102942974981 102954618929

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8842
