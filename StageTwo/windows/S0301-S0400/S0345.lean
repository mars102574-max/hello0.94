import Joins.G04
import Direct300.Search

namespace Direct300.S0345
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1383451043 1387264603 4009527116 4021187383

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0345
