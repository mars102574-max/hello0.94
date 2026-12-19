import Joins.G28
import Direct300.Search

namespace Direct300.S2740
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9928730768 9932185174 31889866811 31901511820

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2740
