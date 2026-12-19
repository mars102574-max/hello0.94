import Joins.G92
import Direct300.Search

namespace Direct300.S9156
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31397823563 31401099602 106599175092 106610819040

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9156
