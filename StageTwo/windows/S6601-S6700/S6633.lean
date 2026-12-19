import Joins.G67
import Direct300.Search

namespace Direct300.S6633
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23077948527 23081270357 77221490742 77233134693

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6633
