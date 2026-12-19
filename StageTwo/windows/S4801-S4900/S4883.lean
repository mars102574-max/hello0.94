import Joins.G49
import Direct300.Search

namespace Direct300.S4883
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17227789524 17231156037 56844579283 56856223233

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4883
