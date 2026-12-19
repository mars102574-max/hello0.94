import Joins.G70
import Direct300.Search

namespace Direct300.S6912
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24003909540 24007225447 80470152627 80481796577

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6912
