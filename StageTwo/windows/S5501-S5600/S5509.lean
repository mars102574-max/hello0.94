import Joins.G56
import Direct300.Search

namespace Direct300.S5509
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19329562827 19332911604 64133691609 64145335560

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5509
