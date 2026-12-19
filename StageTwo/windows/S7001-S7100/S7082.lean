import Joins.G71
import Direct300.Search

namespace Direct300.S7082
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24567318123 24570630547 82449624025 82461267974

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7082
