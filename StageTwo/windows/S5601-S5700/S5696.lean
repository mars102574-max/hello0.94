import Joins.G57
import Direct300.Search

namespace Direct300.S5696
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19955327800 19958671700 66311110150 66322754099

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5696
