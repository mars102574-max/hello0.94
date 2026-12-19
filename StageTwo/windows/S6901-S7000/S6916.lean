import Joins.G70
import Direct300.Search

namespace Direct300.S6916
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24017173043 24020488867 80516728424 80528372374

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S6916
