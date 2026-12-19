import Joins.G71
import Direct300.Search

namespace Direct300.S7025
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24378476426 24381790008 81785918909 81797562859

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7025
