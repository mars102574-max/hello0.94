import Joins.G77
import Direct300.Search

namespace Direct300.S7700
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26610657585 26613958071 89645584758 89657228707

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7700
