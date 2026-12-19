import Joins.G09
import Direct300.Search

namespace Direct300.S0852
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3264905806 3268547501 9908548623 9920180593

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0852
