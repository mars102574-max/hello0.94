import Joins.G27
import Direct300.Search

namespace Direct300.S2654
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9631437166 9634896536 30888395997 30900041007

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2654
