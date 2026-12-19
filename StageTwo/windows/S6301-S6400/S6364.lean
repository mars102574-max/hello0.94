import Joins.G64
import Direct300.Search

namespace Direct300.S6364
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22183576285 22186904086 74089268352 74100912301

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6364
