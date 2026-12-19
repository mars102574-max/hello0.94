import Joins.G02
import Direct300.Search

namespace Direct300.S0132
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 554585521 558585082 1526619067 1538267582

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0132
