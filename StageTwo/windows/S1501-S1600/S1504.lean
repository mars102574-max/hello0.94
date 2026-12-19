import Joins.G16
import Direct300.Search

namespace Direct300.S1504
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5606256134 5609806314 17496635156 17508280165

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1504
