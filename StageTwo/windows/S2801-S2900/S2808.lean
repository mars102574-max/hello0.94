import Joins.G29
import Direct300.Search

namespace Direct300.S2808
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 10163502262 10166952862 32681727449 32693372461

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2808
