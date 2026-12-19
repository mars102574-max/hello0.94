import Joins.G27
import Direct300.Search

namespace Direct300.S2630
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9548394608 9551855395 30608915771 30620560782

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2630
