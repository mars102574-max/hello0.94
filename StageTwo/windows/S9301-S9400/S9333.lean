import Joins.G94
import Direct300.Search

namespace Direct300.S9333
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31977445719 31980719077 108660154139 108671798088

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9333
