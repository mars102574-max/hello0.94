import Joins.G52
import Direct300.Search

namespace Direct300.S5119
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18021461510 18024821061 59592551342 59604195291

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5119
