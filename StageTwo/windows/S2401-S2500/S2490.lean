import Joins.G25
import Direct300.Search

namespace Direct300.S2490
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9063287335 9066756676 28978614451 28990259461

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2490
