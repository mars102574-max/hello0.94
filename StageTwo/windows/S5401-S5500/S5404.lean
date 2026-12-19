import Joins.G55
import Direct300.Search

namespace Direct300.S5404
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 18977792493 18981144087 62911076922 62922720873

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5404
