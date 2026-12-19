import Joins.G12
import Direct300.Search

namespace Direct300.S1105
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4180410207 4184007618 12851436937 12863068907

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1105
