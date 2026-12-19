import Joins.G88
import Direct300.Search

namespace Direct300.S8786
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30184622948 30187904777 102290913815 102302557762

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8786
