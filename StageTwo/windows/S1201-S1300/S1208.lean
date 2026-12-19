import Joins.G13
import Direct300.Search

namespace Direct300.S1208
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4550225410 4553811895 14049712366 14061357372

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1208
