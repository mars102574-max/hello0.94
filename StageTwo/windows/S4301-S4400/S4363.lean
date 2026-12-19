import Joins.G44
import Direct300.Search

namespace Direct300.S4363
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15472932606 15476316150 50789717111 50801362121

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4363
