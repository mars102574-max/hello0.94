import Joins.G64
import Direct300.Search

namespace Direct300.S6365
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22186904086 22190231864 74100912301 74112556250

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6365
