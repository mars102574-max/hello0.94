import Joins.G72
import Direct300.Search

namespace Direct300.S7183
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 24901771372 24905081770 83625662916 83637306868

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S7183
