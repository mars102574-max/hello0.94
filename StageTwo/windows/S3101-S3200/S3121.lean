import Joins.G32
import Direct300.Search

namespace Direct300.S3121
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 11240945517 11244379800 36326615402 36338260413

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3121
