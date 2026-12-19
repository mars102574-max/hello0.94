import Joins.G81
import Direct300.Search

namespace Direct300.S8002
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27606576733 27609871758 93162057478 93173701428

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8002
