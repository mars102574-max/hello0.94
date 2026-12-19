import Joins.G52
import Direct300.Search

namespace Direct300.S5173
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18202836262 18206194269 60221324610 60232968560

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5173
