import Joins.G75
import Direct300.Search

namespace Direct300.S7481
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25887401632 25890706226 87095559837 87107203787

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7481
