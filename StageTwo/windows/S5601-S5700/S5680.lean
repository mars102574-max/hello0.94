import Joins.G57
import Direct300.Search

namespace Direct300.S5680
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19901821907 19905166218 66124806958 66136450908

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5680
