import Joins.G92
import Direct300.Search

namespace Direct300.S9179
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 31473168592 31476444280 106866985929 106878629879

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S9179
