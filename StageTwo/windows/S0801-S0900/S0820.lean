import Joins.G09
import Direct300.Search

namespace Direct300.S0820
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3148263249 3151911553 9536325596 9547957564

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0820
