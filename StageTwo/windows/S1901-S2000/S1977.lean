import Joins.G20
import Direct300.Search

namespace Direct300.S1977
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7274516797 7278022677 23004724616 23016369623

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1977
