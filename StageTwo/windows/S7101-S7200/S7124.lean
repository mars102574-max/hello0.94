import Joins.G72
import Direct300.Search

namespace Direct300.S7124
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24706422564 24709734142 82938669899 82950313851

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7124
