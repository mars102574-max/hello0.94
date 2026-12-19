import Joins.G92
import Direct300.Search

namespace Direct300.S9188
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31502649230 31505924781 106971781473 106983425424

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9188
