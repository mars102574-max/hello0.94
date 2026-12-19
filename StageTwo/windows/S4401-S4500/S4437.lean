import Joins.G45
import Direct300.Search

namespace Direct300.S4437
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15723202700 15726583427 51651377849 51663021796

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4437
