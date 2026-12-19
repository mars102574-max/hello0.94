import Joins.G74
import Direct300.Search

namespace Direct300.S7339
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25417954532 25421261859 85442119024 85453762972

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7339
