import Joins.G82
import Direct300.Search

namespace Direct300.S8169
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28156602205 28159894305 95106597031 95118240980

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8169
