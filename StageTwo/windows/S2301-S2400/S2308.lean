import Joins.G24
import Direct300.Search

namespace Direct300.S2308
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8430789806 8434271086 26859222737 26870867747

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2308
