import Joins.G27
import Direct300.Search

namespace Direct300.S2612
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9486090281 9489552139 30399305603 30410950612

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2612
