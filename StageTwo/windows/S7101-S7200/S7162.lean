import Joins.G72
import Direct300.Search

namespace Direct300.S7162
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24832248418 24835559234 83381139979 83392783927

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7162
