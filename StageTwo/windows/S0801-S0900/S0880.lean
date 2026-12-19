import Joins.G09
import Direct300.Search

namespace Direct300.S0880
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 3366797683 3370433814 10234243772 10245875743

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0880
