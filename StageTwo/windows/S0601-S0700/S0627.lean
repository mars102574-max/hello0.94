import Joins.G07
import Direct300.Search

namespace Direct300.S0627
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2439803496 2443498793 7291355460 7302987429

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0627
