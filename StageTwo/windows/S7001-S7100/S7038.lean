import Joins.G71
import Direct300.Search

namespace Direct300.S7038
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24421551398 24424864715 81937290251 81948934200

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7038
