import Joins.G59
import Direct300.Search

namespace Direct300.S5840
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20436588161 20439928424 67987838864 67999482814

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5840
