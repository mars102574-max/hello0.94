import Joins.G25
import Direct300.Search

namespace Direct300.S2415
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8802905314 8806379456 28105238745 28116883754

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2415
