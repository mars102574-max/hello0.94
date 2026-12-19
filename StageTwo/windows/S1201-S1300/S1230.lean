import Joins.G13
import Direct300.Search

namespace Direct300.S1230
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4629096307 4632679776 14305902572 14317547583

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1230
