import Joins.G71
import Direct300.Search

namespace Direct300.S7059
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24491126781 24494439671 82181813190 82193457140

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7059
