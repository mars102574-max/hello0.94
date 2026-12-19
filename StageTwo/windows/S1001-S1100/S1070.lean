import Joins.G11
import Direct300.Search

namespace Direct300.S1070
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 4054403730 4058006566 12444318000 12455949969

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1070
