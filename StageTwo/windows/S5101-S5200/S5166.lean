import Joins.G52
import Direct300.Search

namespace Direct300.S5166
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18179329418 18182687624 60139816966 60151460914

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5166
