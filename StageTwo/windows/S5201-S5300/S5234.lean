import Joins.G53
import Direct300.Search

namespace Direct300.S5234
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18407622872 18410979156 60931605524 60943249474

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5234
