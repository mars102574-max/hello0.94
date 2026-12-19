import Joins.G51
import Direct300.Search

namespace Direct300.S5063
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17833280581 17836641752 58940490174 58952134124

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5063
