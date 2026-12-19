import Joins.G72
import Direct300.Search

namespace Direct300.S7118
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24686552677 24689864375 82868806206 82880450155

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7118
