import Joins.G82
import Direct300.Search

namespace Direct300.S8158
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28120387961 28123680252 94978513585 94990157536

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8158
