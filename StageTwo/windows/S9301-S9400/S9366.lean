import Joins.G94
import Direct300.Search

namespace Direct300.S9366
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 32085458627 32088731491 109044404469 109056048418

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9366
