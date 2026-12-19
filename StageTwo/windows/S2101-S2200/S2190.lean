import Joins.G22
import Direct300.Search

namespace Direct300.S2190
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8019509465 8022999047 25485111622 25496756632

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2190
