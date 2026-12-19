import Joins.G41
import Direct300.Search

namespace Direct300.S4044
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14391787752 14395182666 47074959105 47086604113

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4044
