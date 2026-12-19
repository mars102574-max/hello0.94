import Joins.G14
import Direct300.Search

namespace Direct300.S1301
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4883191921 4886766039 15132698241 15144343251

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1301
