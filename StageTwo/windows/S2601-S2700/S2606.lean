import Joins.G27
import Direct300.Search

namespace Direct300.S2606
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9465317875 9468780092 30329435547 30341080554

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2606
