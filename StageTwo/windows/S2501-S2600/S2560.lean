import Joins.G26
import Direct300.Search

namespace Direct300.S2560
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9305990687 9309455687 29793765111 29805410120

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2560
