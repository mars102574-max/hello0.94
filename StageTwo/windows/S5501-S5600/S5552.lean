import Joins.G56
import Direct300.Search

namespace Direct300.S5552
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 19473536305 19476883945 64634381434 64646025385

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S5552
