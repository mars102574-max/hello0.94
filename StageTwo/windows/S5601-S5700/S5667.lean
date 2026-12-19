import Joins.G57
import Direct300.Search

namespace Direct300.S5667
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19858343528 19861688173 65973435616 65985079565

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5667
