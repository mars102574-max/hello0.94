import Joins.G07
import Direct300.Search

namespace Direct300.S0601
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 2343624955 2347327776 6988924248 7000556219

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S0601
