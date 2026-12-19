import Joins.G12
import Direct300.Search

namespace Direct300.S1114
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4212781437 4216377483 12956124664 12967756632

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1114
