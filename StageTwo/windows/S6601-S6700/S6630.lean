import Joins.G67
import Direct300.Search

namespace Direct300.S6630
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23067982909 23071304804 77186558893 77198202845

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6630
