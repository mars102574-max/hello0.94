import Joins.G52
import Direct300.Search

namespace Direct300.S5113
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18001303601 18004663324 59522687647 59534331594

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5113
