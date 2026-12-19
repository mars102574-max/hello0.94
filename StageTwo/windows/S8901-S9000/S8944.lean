import Joins.G90
import Direct300.Search

namespace Direct300.S8944
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30702954790 30706234115 104130657819 104142301768

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8944
