import Joins.G89
import Direct300.Search

namespace Direct300.S8865
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30443838334 30447118906 103210785814 103222429767

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8865
