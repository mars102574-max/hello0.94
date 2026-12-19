import Joins.G81
import Direct300.Search

namespace Direct300.S8075
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27847067151 27850360889 94012065786 94023709735

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8075
