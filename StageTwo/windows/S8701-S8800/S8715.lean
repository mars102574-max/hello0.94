import Joins.G88
import Direct300.Search

namespace Direct300.S8715
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 29951572015 29954854986 101464193407 101475837356

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8715
