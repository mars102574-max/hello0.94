import Joins.G29
import Direct300.Search

namespace Direct300.S2805
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10153150133 10156600898 32646792420 32658437430

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2805
