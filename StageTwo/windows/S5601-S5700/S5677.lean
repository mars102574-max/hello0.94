import Joins.G57
import Direct300.Search

namespace Direct300.S5677
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19891788821 19895133209 66089875111 66101519062

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5677
