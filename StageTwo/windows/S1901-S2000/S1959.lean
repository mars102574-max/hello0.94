import Joins.G20
import Direct300.Search

namespace Direct300.S1959
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7211397059 7214904403 22795114446 22806759454

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1959
