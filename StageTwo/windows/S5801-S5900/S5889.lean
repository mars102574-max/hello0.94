import Joins.G59
import Direct300.Search

namespace Direct300.S5889
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20600231799 20603570846 68558392384 68570036335

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5889
