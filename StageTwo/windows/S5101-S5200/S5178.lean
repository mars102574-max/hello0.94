import Joins.G52
import Direct300.Search

namespace Direct300.S5178
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18219626012 18222983877 60279544356 60291188305

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5178
