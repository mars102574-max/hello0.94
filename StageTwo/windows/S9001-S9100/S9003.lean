import Joins.G91
import Direct300.Search

namespace Direct300.S9003
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30896408177 30899686579 104817650835 104829294784

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9003
