import Joins.G50
import Direct300.Search

namespace Direct300.S4978
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17547474035 17550837702 57950754478 57962398426

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S4978
