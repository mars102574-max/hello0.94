import Joins.G83
import Direct300.Search

namespace Direct300.S8290
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28554821227 28558111248 96515514907 96527158857

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8290
