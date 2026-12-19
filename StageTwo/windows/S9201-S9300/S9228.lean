import Joins.G93
import Direct300.Search

namespace Direct300.S9228
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31633659363 31636934305 107437539450 107449183401

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9228
