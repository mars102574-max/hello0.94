import Joins.G60
import Direct300.Search

namespace Direct300.S5945
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20787180508 20790518178 69210453552 69222097499

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5945
