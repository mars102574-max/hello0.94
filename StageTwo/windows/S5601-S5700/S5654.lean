import Joins.G57
import Direct300.Search

namespace Direct300.S5654
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19814860797 19818205777 65822064275 65833708225

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5654
