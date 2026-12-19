import Joins.G69
import Direct300.Search

namespace Direct300.S6830
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 23731934219 23735251839 79515348776 79526992725

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6830
