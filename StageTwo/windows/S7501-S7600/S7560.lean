import Joins.G76
import Direct300.Search

namespace Direct300.S7560
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26148406059 26151709156 88015431842 88027075791

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7560
