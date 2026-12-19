import Joins.G18
import Direct300.Search

namespace Direct300.S1746
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6462391191 6465917066 20314727436 20326372447

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1746
