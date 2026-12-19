import Joins.G58
import Direct300.Search

namespace Direct300.S5795
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20286250481 20289591869 67463861142 67475505089

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5795
