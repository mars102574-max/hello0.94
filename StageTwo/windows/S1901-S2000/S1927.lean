import Joins.G20
import Direct300.Search

namespace Direct300.S1927
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 7099118600 7102628584 22422474143 22434119151

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1927
