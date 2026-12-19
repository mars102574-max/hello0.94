import Joins.G64
import Direct300.Search

namespace Direct300.S6315
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22020486145 22023815064 73518714830 73530358782

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6315
