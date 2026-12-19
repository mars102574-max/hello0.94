import Joins.G20
import Direct300.Search

namespace Direct300.S1975
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7267504793 7271010835 22981434597 22993079605

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1975
