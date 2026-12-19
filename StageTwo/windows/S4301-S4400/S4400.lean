import Joins.G44
import Direct300.Search

namespace Direct300.S4400
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15598092088 15601474064 51220551720 51232195669

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4400
