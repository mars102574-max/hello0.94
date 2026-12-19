import Joins.G75
import Direct300.Search

namespace Direct300.S7476
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25870878378 25874183067 87037340092 87048984042

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7476
