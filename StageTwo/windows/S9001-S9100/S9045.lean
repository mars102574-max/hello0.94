import Joins.G91
import Direct300.Search

namespace Direct300.S9045
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31034087671 31037365420 105306696709 105318340658

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9045
