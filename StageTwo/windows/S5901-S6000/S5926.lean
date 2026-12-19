import Joins.G60
import Direct300.Search

namespace Direct300.S5926
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20723760115 20727098251 68989218513 69000862463

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5926
