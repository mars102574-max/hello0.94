import Joins.G28
import Direct300.Search

namespace Direct300.S2723
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9869997170 9873452543 31691901649 31703546657

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2723
