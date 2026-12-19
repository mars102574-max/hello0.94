import Joins.G03
import Direct300.Search

namespace Direct300.S0253
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 1029997536 1033870471 2936782618 2948442887

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0253
