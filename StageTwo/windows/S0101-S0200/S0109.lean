import Joins.G02
import Direct300.Search

namespace Direct300.S0109
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 462130740 466170393 1258703255 1270351771

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0109
