import Joins.G17
import Direct300.Search

namespace Direct300.S1696
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 6285978043 6289508625 19732476966 19744121975

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1696
