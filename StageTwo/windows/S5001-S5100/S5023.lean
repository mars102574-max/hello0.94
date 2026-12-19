import Joins.G51
import Direct300.Search

namespace Direct300.S5023
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17698809814 17702172154 58474732201 58486376151

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5023
