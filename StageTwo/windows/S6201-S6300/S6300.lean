import Joins.G63
import Direct300.Search

namespace Direct300.S6300
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 21970549622 21973878885 73344055589 73355699542

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6300
