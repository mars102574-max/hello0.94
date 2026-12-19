import Joins.G27
import Direct300.Search

namespace Direct300.S2604
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9458393260 9461855598 30306145526 30317790537

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2604
