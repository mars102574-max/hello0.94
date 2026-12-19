import Joins.G76
import Direct300.Search

namespace Direct300.S7546
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26102160720 26105464081 87852416552 87864060500

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7546
