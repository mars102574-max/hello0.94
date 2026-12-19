import Joins.G17
import Direct300.Search

namespace Direct300.S1650
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6123466813 6127001861 19196806533 19208451540

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1650
