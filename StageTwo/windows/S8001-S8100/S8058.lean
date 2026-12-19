import Joins.G81
import Direct300.Search

namespace Direct300.S8058
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27791070916 27794364952 93814118646 93825762594

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8058
