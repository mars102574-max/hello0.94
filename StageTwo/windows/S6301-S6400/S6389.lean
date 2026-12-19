import Joins.G64
import Direct300.Search

namespace Direct300.S6389
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22266764507 22270091742 74380367086 74392011038

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6389
