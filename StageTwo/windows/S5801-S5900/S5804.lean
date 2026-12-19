import Joins.G59
import Direct300.Search

namespace Direct300.S5804
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 20316322075 20319663238 67568656684 67580300635

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5804
