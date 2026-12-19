import Joins.G71
import Direct300.Search

namespace Direct300.S7016
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24348653273 24351967038 81681123367 81692767314

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7016
