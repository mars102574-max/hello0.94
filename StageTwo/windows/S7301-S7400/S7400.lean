import Joins.G74
import Direct300.Search

namespace Direct300.S7400
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 25619666014 25622972160 86152399938 86164043886

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7400
