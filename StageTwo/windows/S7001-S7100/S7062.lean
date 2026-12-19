import Joins.G71
import Direct300.Search

namespace Direct300.S7062
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24501065390 24504378219 82216745038 82228388987

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7062
