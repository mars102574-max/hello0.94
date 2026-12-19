import Joins.G27
import Direct300.Search

namespace Direct300.S2616
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9499937356 9503398975 30445885642 30457530649

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2616
