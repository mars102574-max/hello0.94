import Joins.G91
import Direct300.Search

namespace Direct300.S9094
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31194679178 31197956169 105877250231 105888894178

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9094
