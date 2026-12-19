import Joins.G70
import Direct300.Search

namespace Direct300.S6928
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24056961562 24060277137 80656455818 80668099767

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6928
