import Joins.G51
import Direct300.Search

namespace Direct300.S5055
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17806390166 17809751570 58847338580 58858982530

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5055
