import Joins.G51
import Direct300.Search

namespace Direct300.S5034
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17735793940 17739155957 58602815642 58614459590

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5034
