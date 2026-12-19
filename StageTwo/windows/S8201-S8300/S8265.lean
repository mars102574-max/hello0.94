import Joins.G83
import Direct300.Search

namespace Direct300.S8265
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28472565157 28475855605 96224416174 96236060124

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8265
