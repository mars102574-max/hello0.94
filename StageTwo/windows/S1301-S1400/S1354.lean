import Joins.G14
import Direct300.Search

namespace Direct300.S1354
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5072446690 5076014184 15749883741 15761528749

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1354
