import Joins.G88
import Direct300.Search

namespace Direct300.S8730
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30000814885 30004097614 101638852647 101650496596

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8730
