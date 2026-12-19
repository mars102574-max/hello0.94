import Joins.G72
import Direct300.Search

namespace Direct300.S7110
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24660058367 24663370226 82775654611 82787298560

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7110
