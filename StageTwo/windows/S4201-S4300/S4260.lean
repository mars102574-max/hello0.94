import Joins.G43
import Direct300.Search

namespace Direct300.S4260
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15124242745 15127629859 49590281140 49601926150

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4260
