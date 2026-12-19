import Joins.G69
import Direct300.Search

namespace Direct300.S6809
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23662259330 23665577392 79270825840 79282469786

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6809
