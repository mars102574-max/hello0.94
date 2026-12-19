import Joins.G79
import Direct300.Search

namespace Direct300.S7803
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26950511116 26953809714 90844911548 90856555498

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7803
