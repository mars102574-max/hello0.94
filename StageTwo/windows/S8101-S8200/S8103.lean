import Joins.G82
import Direct300.Search

namespace Direct300.S8103
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27939285200 27942578448 94338096368 94349740317

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8103
