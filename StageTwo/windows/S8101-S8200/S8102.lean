import Joins.G82
import Direct300.Search

namespace Direct300.S8102
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 27935991935 27939285200 94326452420 94338096368

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8102
