import Joins.G78
import Direct300.Search

namespace Direct300.S7758
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 26802055337 26805354757 90320933824 90332577775

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7758
