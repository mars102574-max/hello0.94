import Joins.G20
import Direct300.Search

namespace Direct300.S1961
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7218411667 7221918848 22818404466 22830049475

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1961
