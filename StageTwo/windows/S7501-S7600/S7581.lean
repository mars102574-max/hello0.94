import Joins.G76
import Direct300.Search

namespace Direct300.S7581
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26217767147 26221069849 88259954780 88271598728

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7581
