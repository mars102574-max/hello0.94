import Joins.G91
import Direct300.Search

namespace Direct300.S9069
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31112749375 31116026753 105586151495 105597795446

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9069
