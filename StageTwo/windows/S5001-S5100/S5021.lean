import Joins.G51
import Direct300.Search

namespace Direct300.S5021
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17692085046 17695447444 58451444301 58463088248

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5021
