import Joins.G71
import Direct300.Search

namespace Direct300.S7033
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24404984509 24408297928 81879070505 81890714456

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7033
