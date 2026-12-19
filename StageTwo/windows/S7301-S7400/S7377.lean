import Joins.G74
import Direct300.Search

namespace Direct300.S7377
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25543619325 25546925915 85884589101 85896233049

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7377
