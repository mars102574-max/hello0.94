import Joins.G72
import Direct300.Search

namespace Direct300.S7175
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24875287474 24878598031 83532511320 83544155270

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7175
