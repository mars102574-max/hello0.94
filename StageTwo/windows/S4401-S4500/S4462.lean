import Joins.G45
import Direct300.Search

namespace Direct300.S4462
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15807710838 15811090729 51942476582 51954120532

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4462
