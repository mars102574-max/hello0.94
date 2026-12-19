import Joins.G58
import Direct300.Search

namespace Direct300.S5703
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19978734565 19982078286 66392617796 66404261744

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5703
