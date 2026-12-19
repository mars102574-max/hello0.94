import Joins.G92
import Direct300.Search

namespace Direct300.S9181
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31479719952 31482995609 106890273827 106901917777

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9181
