import Joins.G88
import Direct300.Search

namespace Direct300.S8738
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30027076266 30030358866 101732004241 101743648191

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8738
