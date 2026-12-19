import Joins.G01
import Direct300.Search

namespace Direct300.S0091
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 387974320 391985156 1045923507 1057377781

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0091
