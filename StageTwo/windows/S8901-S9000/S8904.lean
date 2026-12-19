import Joins.G90
import Direct300.Search

namespace Direct300.S8904
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30571768890 30575048844 103664899844 103676543791

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8904
