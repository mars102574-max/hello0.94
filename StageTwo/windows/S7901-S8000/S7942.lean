import Joins.G80
import Direct300.Search

namespace Direct300.S7942
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27408842743 27412138835 92463420515 92475064465

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7942
