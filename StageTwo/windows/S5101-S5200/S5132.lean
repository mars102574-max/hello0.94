import Joins.G52
import Direct300.Search

namespace Direct300.S5132
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18065133431 18068492608 59743922686 59755566633

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5132
