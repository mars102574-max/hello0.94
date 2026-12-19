import Joins.G40
import Direct300.Search

namespace Direct300.S3949
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14069100002 14072498492 45968683208 45980328219

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3949
