import Joins.G88
import Direct300.Search

namespace Direct300.S8780
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30164931634 30168213559 102221050118 102232694065

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8780
