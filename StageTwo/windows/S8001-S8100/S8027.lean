import Joins.G81
import Direct300.Search

namespace Direct300.S8027
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27688947046 27692241629 93453156213 93464800164

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8027
