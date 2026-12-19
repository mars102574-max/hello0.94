import Joins.G08
import Direct300.Search

namespace Direct300.S0780
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3002154928 3005811902 9071046810 9082678781

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0780
