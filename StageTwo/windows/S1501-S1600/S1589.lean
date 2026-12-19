import Joins.G16
import Direct300.Search

namespace Direct300.S1589
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 5907639869 5911181055 18486460957 18498105967

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S1589
