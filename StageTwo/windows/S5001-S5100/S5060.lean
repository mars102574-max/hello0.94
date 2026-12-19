import Joins.G51
import Direct300.Search

namespace Direct300.S5060
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17823196894 17826558152 58905558327 58917202275

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5060
