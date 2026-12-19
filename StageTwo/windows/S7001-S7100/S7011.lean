import Joins.G71
import Direct300.Search

namespace Direct300.S7011
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24332084139 24335398007 81622903618 81634547568

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7011
