import Joins.G25
import Direct300.Search

namespace Direct300.S2416
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 8806379456 8809853533 28116883754 28128528764

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2416
