import Joins.G51
import Direct300.Search

namespace Direct300.S5064
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17836641752 17840002894 58952134124 58963778075

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5064
