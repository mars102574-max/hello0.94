import Joins.G81
import Direct300.Search

namespace Direct300.S8076
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27850360889 27853654610 94023709735 94035353685

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8076
