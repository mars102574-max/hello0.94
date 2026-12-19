import Joins.G59
import Direct300.Search

namespace Direct300.S5885
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20586875365 20590214511 68511816587 68523460538

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5885
