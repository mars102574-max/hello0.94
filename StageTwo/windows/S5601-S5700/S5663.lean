import Joins.G57
import Direct300.Search

namespace Direct300.S5663
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19844964690 19848309438 65926859819 65938503767

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5663
