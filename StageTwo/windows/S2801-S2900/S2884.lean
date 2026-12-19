import Joins.G29
import Direct300.Search

namespace Direct300.S2884
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10425591880 10429038342 33566748166 33578393176

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2884
