import Joins.G70
import Direct300.Search

namespace Direct300.S6933
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24073539231 24076854703 80714675565 80726319515

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6933
