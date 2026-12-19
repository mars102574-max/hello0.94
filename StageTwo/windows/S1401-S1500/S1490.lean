import Joins.G15
import Direct300.Search

namespace Direct300.S1490
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5556542121 5560093835 17333605024 17345250031

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1490
