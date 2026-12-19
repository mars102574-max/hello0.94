import Joins.G28
import Direct300.Search

namespace Direct300.S2762
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10004714626 10008167789 32146057016 32157702025

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2762
