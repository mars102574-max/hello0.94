import Joins.G91
import Direct300.Search

namespace Direct300.S9080
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31148799677 31152076885 105714234936 105725878888

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9080
