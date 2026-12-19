import Joins.G51
import Direct300.Search

namespace Direct300.S5003
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 17631556841 17634919769 58241853211 58253497159

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5003
