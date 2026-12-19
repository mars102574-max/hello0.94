import Joins.G41
import Direct300.Search

namespace Direct300.S4081
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 14517374918 14520768465 47505824451 47517469462

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4081
