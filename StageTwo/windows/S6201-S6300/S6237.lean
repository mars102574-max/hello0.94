import Joins.G63
import Direct300.Search

namespace Direct300.S6237
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21760759663 21764090379 72610486779 72622130728

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6237
