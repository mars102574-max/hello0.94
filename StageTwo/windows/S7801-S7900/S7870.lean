import Joins.G79
import Direct300.Search

namespace Direct300.S7870
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27171477046 27174774430 91625056157 91636700107

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7870
