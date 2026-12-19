import Joins.G89
import Direct300.Search

namespace Direct300.S8832
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30335570576 30338851671 102826535487 102838179434

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8832
