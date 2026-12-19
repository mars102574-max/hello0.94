import Joins.G82
import Direct300.Search

namespace Direct300.S8146
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28080879120 28084171619 94838786193 94850430143

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8146
