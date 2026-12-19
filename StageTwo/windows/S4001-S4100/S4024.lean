import Joins.G41
import Direct300.Search

namespace Direct300.S4024
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14323881648 14327277308 46842058915 46853703925

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4024
