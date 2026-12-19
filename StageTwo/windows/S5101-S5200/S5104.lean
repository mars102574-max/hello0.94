import Joins.G52
import Direct300.Search

namespace Direct300.S5104
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17971064792 17974424775 59417892100 59429536051

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5104
