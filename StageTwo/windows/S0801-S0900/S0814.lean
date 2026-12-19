import Joins.G09
import Direct300.Search

namespace Direct300.S0814
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3126368981 3130018555 9466533779 9478165745

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0814
