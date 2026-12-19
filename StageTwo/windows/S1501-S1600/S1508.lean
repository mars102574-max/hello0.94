import Joins.G16
import Direct300.Search

namespace Direct300.S1508
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5620456200 5624005945 17543215192 17554860202

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1508
