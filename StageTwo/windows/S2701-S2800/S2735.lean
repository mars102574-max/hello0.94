import Joins.G28
import Direct300.Search

namespace Direct300.S2735
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9911457887 9914912577 31831641761 31843286771

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2735
