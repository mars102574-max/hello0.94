import Joins.G14
import Direct300.Search

namespace Direct300.S1392
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5207926357 5211489274 16192394100 16204039109

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1392
