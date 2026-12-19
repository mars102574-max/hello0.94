import Joins.G54
import Direct300.Search

namespace Direct300.S5355
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18813531071 18816884000 62340523401 62352167350

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5355
