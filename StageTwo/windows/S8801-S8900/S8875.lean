import Joins.G89
import Direct300.Search

namespace Direct300.S8875
set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 0
set_option Elab.async false

-- Search (lower,upper] in Lean. Counts are claims checked by the two Turing bounds.
direct300_slice 30476643335 30479923748 103327225311 103338869261

def solved : Solved plan := ⟨rows, certificate⟩

end Direct300.S8875
