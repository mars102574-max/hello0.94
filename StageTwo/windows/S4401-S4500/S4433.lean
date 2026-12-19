import Joins.G45
import Direct300.Search

namespace Direct300.S4433
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 15709679452 15713060315 51604802049 51616446000

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4433
