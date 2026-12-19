import Joins.G27
import Direct300.Search

namespace Direct300.S2615
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9496475676 9499937356 30434240628 30445885642

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2615
