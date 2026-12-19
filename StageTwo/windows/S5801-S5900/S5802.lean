import Joins.G59
import Direct300.Search

namespace Direct300.S5802
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20309639674 20312980887 67545368785 67557012735

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5802
