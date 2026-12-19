import Joins.G41
import Direct300.Search

namespace Direct300.S4054
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14425735225 14429129768 47191409200 47203054207

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4054
