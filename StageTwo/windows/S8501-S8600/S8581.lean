import Joins.G86
import Direct300.Search

namespace Direct300.S8581
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29511507036 29514792189 99903904184 99915548134

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8581
