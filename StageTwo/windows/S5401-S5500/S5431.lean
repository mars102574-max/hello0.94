import Joins.G55
import Direct300.Search

namespace Direct300.S5431
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19068276026 19071626890 63225463558 63237107508

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5431
