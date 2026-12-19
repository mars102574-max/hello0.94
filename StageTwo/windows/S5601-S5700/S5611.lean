import Joins.G57
import Direct300.Search

namespace Direct300.S5611
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19671002156 19674348251 65321374450 65333018400

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5611
