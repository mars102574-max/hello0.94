import Joins.G19
import Direct300.Search

namespace Direct300.S1845
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6811012146 6814529119 21467583371 21479228381

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1845
