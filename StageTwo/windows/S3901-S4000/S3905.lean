import Joins.G40
import Direct300.Search

namespace Direct300.S3905
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 13919528554 13922928732 45456302792 45467947803

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S3905
