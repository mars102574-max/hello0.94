import Joins.G72
import Direct300.Search

namespace Direct300.S7130
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24726291729 24729603186 83008533598 83020177546

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7130
