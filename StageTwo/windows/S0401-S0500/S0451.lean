import Joins.G05
import Direct300.Search

namespace Direct300.S0451
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1784494069 1788248689 5244128805 5255760777

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0451
