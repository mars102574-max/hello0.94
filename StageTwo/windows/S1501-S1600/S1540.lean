import Joins.G16
import Direct300.Search

namespace Direct300.S1540
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5733994501 5737540806 17915855495 17927500506

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1540
