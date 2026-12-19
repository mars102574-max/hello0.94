import Joins.G20
import Direct300.Search

namespace Direct300.S1958
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7207889632 7211397059 22783469436 22795114446

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1958
