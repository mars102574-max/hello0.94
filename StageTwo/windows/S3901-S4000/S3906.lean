import Joins.G40
import Direct300.Search

namespace Direct300.S3906
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13922928732 13926328871 45467947803 45479592812

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3906
