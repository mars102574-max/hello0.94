import Joins.G65
import Direct300.Search

namespace Direct300.S6415
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 22353265268 22356591916 74683109773 74694753722

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6415
