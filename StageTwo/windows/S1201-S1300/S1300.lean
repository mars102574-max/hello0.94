import Joins.G13
import Direct300.Search

namespace Direct300.S1300
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4879617675 4883191921 15121053232 15132698241

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1300
