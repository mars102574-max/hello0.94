import Joins.G85
import Direct300.Search

namespace Direct300.S8403
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 28926486258 28929774367 97831281192 97842925141

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8403
