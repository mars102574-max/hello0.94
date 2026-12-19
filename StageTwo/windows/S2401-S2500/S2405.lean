import Joins.G25
import Direct300.Search

namespace Direct300.S2405
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8768160308 8771635102 27988788651 28000433660

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2405
