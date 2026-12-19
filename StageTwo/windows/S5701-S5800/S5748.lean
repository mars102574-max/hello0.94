import Joins.G58
import Direct300.Search

namespace Direct300.S5748
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20129176773 20132519348 66916595518 66928239466

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5748
