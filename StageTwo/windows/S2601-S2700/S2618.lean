import Joins.G27
import Direct300.Search

namespace Direct300.S2618
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 9506860535 9510322035 30469175660 30480820668

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S2618
