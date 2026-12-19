import Joins.G59
import Direct300.Search

namespace Direct300.S5900
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20636959955 20640298731 68686475827 68698119780

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5900
